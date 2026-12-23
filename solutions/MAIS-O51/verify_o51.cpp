// Exact rational certificates for the I=1 examples in PROOF_NOTE.md.
// g++ -std=c++17 -O2 verify_o51.cpp -lgmpxx -lgmp -o verify_o51 && ./verify_o51
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using Q = mpq_class;
using E = std::array<int,3>; // t, x, z
using Point = std::array<Q,3>;
void check(bool ok) { if (!ok) throw std::runtime_error("certificate failed"); }
Q power(Q a, int n) { Q r=1; while(n-->0) r*=a; return r; }
int choose(int n, int k) {
    int b=1;
    for(int j=1;j<=k;++j) b=b*(n+1-j)/j;
    return b;
}
struct Poly {
    std::map<E,Q> p;
    Poly() = default;
    Poly(Q c) { p[{0,0,0}]=c; }
    Poly(int c) : Poly(Q(c)) {}
    Q operator[](E e) const { auto it=p.find(e); return it==p.end()?Q(0):it->second; }
};
Poly var(int i) { Poly p; E e{}; e[i]=1; p.p[e]=1; return p; }
Poly operator+(Poly a, const Poly& b) { for(auto& [e,c]:b.p) a.p[e]+=c; return a; }
Poly operator-(Poly a, const Poly& b) { for(auto& [e,c]:b.p) a.p[e]-=c; return a; }
Poly operator*(const Poly& a, const Poly& b) {
    Poly f;
    for(auto& [e,c]:a.p) for(auto& [h,d]:b.p)
        f.p[{e[0]+h[0],e[1]+h[1],e[2]+h[2]}]+=c*d;
    return f;
}
Poly sq(const Poly& a) { return a*a; }
Poly cube(const Poly& a) { return a*a*a; }
Poly fourth(const Poly& a) { return sq(sq(a)); }
Poly affine(Poly f,Point lo,Point width) {
    for(int i=0;i<3;++i) {
        Poly g;
        for(auto& [e,c]:f.p) for(int j=0;j<=e[i];++j) {
            E h=e; h[i]=j;
            g.p[h]+=c*choose(e[i],j)*power(lo[i],e[i]-j)*power(width[i],j);
        }
        f=g;
    }
    return f;
}
// Tensor Bernstein coefficients on the unit cube, degree by degree.
struct Box {
    E n{};
    std::vector<Q> b;
    Point lo{0,0,0}, hi{1,1,1};
    explicit Box(Poly f) {
        for(auto& [e,c]:f.p) if(c!=0) for(int i=0;i<3;++i) n[i]=std::max(n[i],e[i]);
        for(int i=0;i<3;++i) {
            Poly g;
            for(auto& [e,c]:f.p) for(int j=e[i];j<=n[i];++j) {
                E h=e; h[i]=j; g.p[h]+=c*choose(j,e[i])/choose(n[i],e[i]);
            }
            f=g;
        }
        for(int k=0;k<=n[2];++k) for(int j=0;j<=n[1];++j) for(int i=0;i<=n[0];++i)
            b.push_back(f[{i,j,k}]);
    }
    std::array<Box,2> split(int i) const {
        std::array<Box,2> halves{*this,*this};
        auto& a=halves[0]; auto& c=halves[1];
        a.hi[i]=c.lo[i]=(lo[i]+hi[i])/2;
        int d=n[i],s=1;
        for(int j=0;j<i;++j) s*=n[j]+1;
        for(int l=0;l<(int)b.size();++l) if((l/s)%(d+1)==0) {
            std::vector<Q> r;
            for(int j=0;j<=d;++j) r.push_back(b[l+s*j]);
            for(int h=0;h<=d;++h) {
                a.b[l+s*h]=r[0]; c.b[l+s*(d-h)]=r[d-h];
                for(int j=0;j<d-h;++j) r[j]=(r[j]+r[j+1])/2;
            }
        }
        return halves;
    }
};
const Point contact{1,Q(1,8),Q(1,8)};
// Near the balanced equality, bound every monomial of degree d>=3 by
// radius^(d-2) times the squared Euclidean distance from the contact.
Q local_radius(const Poly& f) {
    Poly g=affine(f,contact,{1,1,1});
    Q d=g[{1,1,0}]/2,e=g[{1,0,1}]/2,h=g[{0,1,1}]/2;
    for(Q r=1;r>=Q(1,65536);r/=2) {
        Q tail=0;
        for(auto& [k,v]:g.p) {
            int n=k[0]+k[1]+k[2];
            if(n<2) check(v==0);
            if(n>2) tail+=abs(v)*power(r,n-2);
        }
        Q a=g[{2,0,0}]-tail,b=g[{0,2,0}]-tail,c=g[{0,0,2}]-tail;
        if(a>0 && a*b>d*d && a*b*c+2*d*e*h>a*h*h+b*e*e+c*d*d) return r;
    }
    throw std::runtime_error("local form uncertified");
}
struct Count { int positive=0,local=0; };
void cover(const Box& box, Q radius, Count& count, int depth=0) {
    if(*std::min_element(box.b.begin(),box.b.end())>0) { ++count.positive; return; }
    bool near=radius>0;
    for(int i=0;i<3;++i)
        near=near && box.lo[i]>=contact[i]-radius && box.hi[i]<=contact[i]+radius;
    if(near) { ++count.local; return; }
    check(depth<64);
    int dim=box.n[2]==0?2:3;
    for(auto& part:box.split(depth%dim)) cover(part,radius,count,depth+1);
}
void certify(const char *name,const Poly& f,bool equality=false) {
    Q radius=equality?local_radius(f):Q(0); Count n;
    cover(Box(f),radius,n);
    std::cout<<name<<": "<<n.positive<<" strict boxes, "<<n.local<<" local boxes, radius "<<radius<<'\n';
}
int main() {
    const Q m(1,6),mu(1,4),V(5,48), lower(117,5000);
    const Poly t=var(0),x=var(1),z=var(2),j=Q(1,96)*fourth(1-x);
    const Poly N=sq(x)-Q(1,2)*x+m-Q(1,12)*cube(1-x);
    const Poly a=m+mu*t*(x-mu)+j*cube(t), b=m+Q(1,2)*t*(x-mu)+N*sq(t)-2*j*cube(t);
    const Poly y=1-t+t*z,w=(1-t)*z;
    const Poly am=m*sq(t)+mu*t*(y-mu)+Q(1,96)*cube(t)*fourth(1-z);
    const Poly bm=m*fourth(t)+Q(1,2)*cube(t)*(y-mu)+sq(t)*(sq(y)-Q(1,2)*y+m)
                  -fourth(t)*t*(Q(1,12)*cube(1-z)+Q(1,48)*fourth(1-z));
    const Poly aw=Q(1,2)*(m*sq(t)+mu*t*w+m*sq(t)*w+Q(1,8)*t*sq(w))+Q(1,32)*cube(t);
    const Poly bw=Q(1,2)*(m*fourth(t)+Q(1,2)*cube(t)*w+sq(t)*sq(w)+m*fourth(t)*w
                  +mu*cube(t)*sq(w)+Q(1,3)*sq(t)*cube(w))+Q(1,48)*fourth(t)*t;
    const Poly au=V*sq(t),bu=V*(fourth(t)+sq(t));
    // The certificate proves positivity of f = -H in the note.
    auto negativeH=[&](Q K,Q lam,Q C,const Poly& A,const Poly& B) {
        return Poly(Q(C-K))*(b+B+Poly(Q(2*lam))*sq(t))-sq(a+A);
    };
    certify("M at lower",negativeH(V,lower,Q(2*m),am,bm));
    certify("W at lower",negativeH(V,lower,Q(2*m),aw,bw));
    Poly u;
    const Poly hu=negativeH(V,lower,Q(m+V),au,bu);
    for(auto& [k,v]:hu.p) if(v!=0) {
        check(k[0]>=2); E e=k; e[0]-=2; u.p[e]=v/m;
    }
    certify("U at lower, x>=1/8",affine(u,{0,Q(1,8),0},{1,Q(7,8),1}));
    // On this strip test [g(t,x) - g(0,x)]/t, independent of lambda.
    Poly slope;
    for(auto& [k,v]:u.p) if(k[0]>0) { E e=k; --e[0]; slope.p[e]=v; }
    certify("U slope, x<=1/8",affine(slope,{0,0,0},{1,Q(1,8),1}));
    // Check lower < (V - min Q*)/2 by a rational witness for min Q*.
    const Q r(1,12), qstar=r*r-r/2+m-power(1-r,3)/12-3*power(r-mu,2)/8;
    check(2*lower<V-qstar);
    Poly f=affine(a,contact,{1,1,1}),g=affine(b,contact,{1,1,1});
    Q R=f[{0,0,0}],T=g[{0,0,0}],D=f[{0,1,0}],E1=g[{0,1,0}];
    Q lam=R*E1/(2*D)-T, K=2*m-4*R*D/E1, scale=2*D/E1;
    check(lam>0 && lam<lower && K<V && scale>0);
    std::cout<<"Balanced lambda="<<lam<<", F="<<K<<", u="<<scale<<'\n';
    certify("M at balanced",negativeH(K,lam,Q(2*m),am,bm),true);
    certify("W at balanced",negativeH(K,lam,Q(2*m),aw,bw));
    certify("U at balanced",negativeH(K,lam,Q(m+V),au,bu));
    // At S=3/4 the balanced witness beats P above the pure-face threshold.
    const Q moment(1,12), variance(13,192), penalty(1,28), tail(7,8);
    const Q a0=moment+power(tail,4)/384;
    const Q b0=moment+variance-power(tail,3)/16-power(tail,4)/192;
    const Q gain=4*a0*a0-2*(2*moment-variance)*(b0+penalty);
    check(gain>0 && penalty>variance/2);
    std::cout<<"S=3/4 witness: H="<<gain<<'\n';
    std::cout<<"All exact slice certificates passed.\n";
}
