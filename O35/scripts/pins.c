/* Importance-sampled Bayes risk of noisy posterior-median search with coordinate (pin) cuts.
   d coordinates, truth uniform on [0,1]^d, each answer = 1{x_i > c} xor Bern(z) flip.
   Schedules: 0 = round robin (fixed), 1 = adaptive (query the coordinate with the largest
   posterior mean absolute deviation about its median).  Estimate: coordinatewise posterior median.  Loss: max-norm error.
   IS: defensive mixture over tilt profiles (all-coordinates tilt qa; one coordinate tilt q1;
   untilted).  Output: for each n, weighted mean loss and its standard error.
   usage: pins d z schedule nmax samples seed */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define MAXK 2048
typedef struct { int k; double b[MAXK+1]; double lw[MAXK]; } Post; /* pieces [b[j],b[j+1]) log-weight lw[j] */
static unsigned long long rs;
static double U(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return (rs>>11)*(1.0/9007199254740992.0); }
static void masses(const Post*p,double*m,double*tot){ double mx=-1e300; for(int j=0;j<p->k;j++) if(p->lw[j]>mx) mx=p->lw[j];
  double t=0; for(int j=0;j<p->k;j++){ m[j]=exp(p->lw[j]-mx)*(p->b[j+1]-p->b[j]); t+=m[j]; } *tot=t; }
static double QA=1.0;
static double quant_a(const Post*p,double frac,double al){ Post q=*p; for(int j=0;j<q.k;j++) q.lw[j]*=al; double m[MAXK],t; masses(&q,m,&t); double target=frac*t,c=0;
  for(int j=0;j<q.k;j++){ if(c+m[j]>=target && m[j]>0){ double f=(target-c)/m[j]; return q.b[j]+f*(q.b[j+1]-q.b[j]); } c+=m[j]; }
  return q.b[q.k]; }
static double quant(const Post*p,double frac){ double m[MAXK],t; masses(p,m,&t); double target=frac*t,c=0;
  for(int j=0;j<p->k;j++){ if(c+m[j]>=target && m[j]>0){ double f=(target-c)/m[j]; return p->b[j]+f*(p->b[j+1]-p->b[j]); } c+=m[j]; }
  return p->b[p->k]; }
static double mad(const Post*p,double med){ double m[MAXK],t; masses(p,m,&t); double s=0;
  for(int j=0;j<p->k;j++){ double a=p->b[j],bb=p->b[j+1]; if(m[j]<=0) continue; double dens=m[j]/(bb-a);
    /* integral of |x-med| over [a,bb] */
    double I; if(med<=a) I=((bb-med)*(bb-med)-(a-med)*(a-med))/2; else if(med>=bb) I=((med-a)*(med-a)-(med-bb)*(med-bb))/2;
    else I=((med-a)*(med-a)+(bb-med)*(bb-med))/2; s+=dens*I; }
  return s/t; }
static void cut(Post*p,double c,int ans,double lz,double l1z){ /* ans=1 means "x>c" reported */
  int j=0; while(j<p->k && !(c>=p->b[j] && c<p->b[j+1])) j++;
  if(j<p->k && c>p->b[j] && p->k<MAXK){ memmove(&p->b[j+2],&p->b[j+1],sizeof(double)*(p->k-j)); memmove(&p->lw[j+1],&p->lw[j],sizeof(double)*(p->k-j)); p->b[j+1]=c; p->k++; }
  for(int i=0;i<p->k;i++){ int right = p->b[i] >= c; p->lw[i] += (right==ans)? l1z : lz; } }
int main(int argc,char**argv){
  int d=atoi(argv[1]); double z=atof(argv[2]); int sched=atoi(argv[3]); int nmax=atoi(argv[4]); long S=atol(argv[5]); rs=strtoull(argv[6],0,10)*2654435761ULL+88172645463325252ULL; if(argc>7) QA=atof(argv[7]);
  double lz=log(z),l1z=log(1-z);
  double ra=1.0/d, aa=1/(1+ra); double qa=pow(z,aa)/(pow(z,aa)+pow(1-z,aa)); double q1=sqrt(z)/(sqrt(z)+sqrt(1-z));
  /* profiles: 0 untilted; 1 all qa; 2..d+1 coordinate i at q1, others z */
  int P=d+2; if(argc>8 && atoi(argv[8])==1) P=1; /* P=1: plain Monte Carlo */ double prof[16][8];
  for(int i=0;i<d;i++){ prof[0][i]=z; prof[1][i]=qa; } for(int k=0;k<d;k++) for(int i=0;i<d;i++) prof[2+k][i]=(i==k)?q1:z;
  double *sw=calloc(nmax+1,sizeof(double)),*sw2=calloc(nmax+1,sizeof(double));
  Post *po=malloc(sizeof(Post)*d);
  for(long s=0;s<S;s++){
    int pk=(int)(U()*P); double x[8]; for(int i=0;i<d;i++){ x[i]=U(); po[i].k=1; po[i].b[0]=-x[i]; po[i].b[1]=1-x[i]; x[i]=0; /* truth-centred coordinates for precision */ po[i].lw[0]=0; }
    double llz=0, llp[16]; for(int k=0;k<P;k++) llp[k]=0;  /* log-likelihoods of flip pattern */
    int rr=0;
    for(int n=0;n<=nmax;n++){
      /* record loss at time n */
      double L=0; for(int i=0;i<d;i++){ double med=quant(&po[i],0.5); double e=fabs(med-x[i]); if(e>L) L=e; }
      double mx=-1e300; for(int k=0;k<P;k++) if(llp[k]>mx) mx=llp[k];
      double den=0; for(int k=0;k<P;k++) den+=exp(llp[k]-mx)/P; double w=exp(llz-mx)/den;
      sw[n]+=w*L; sw2[n]+=w*w*L*L;
      if(n==nmax) break;
      int i;
      if(sched==0){ i=rr; rr=(rr+1)%d; }
      else { double best=-1; i=0; for(int j=0;j<d;j++){ double med=quant(&po[j],0.5); double v=mad(&po[j],med); if(v>best){best=v;i=j;} } }
      double c=quant_a(&po[i],0.5,QA);
      int truth = x[i]>c; double qf=prof[pk][i]; int flip = U()<qf; int ans = truth^flip;
      llz += flip? lz : l1z; for(int k=0;k<P;k++) llp[k] += flip? log(prof[k][i]) : log(1-prof[k][i]);
      cut(&po[i],c,ans,lz,l1z);
    }
  }
  for(int n=0;n<=nmax;n++){ double m=sw[n]/S, v=sw2[n]/S-m*m; printf("%d %.6e %.3e\n",n,m,sqrt(fabs(v)/S)); }
  return 0; }
