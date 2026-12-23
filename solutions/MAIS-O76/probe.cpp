// CPU falsification probes for O76. All updates use pre-step parameters.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>

using RNG = std::mt19937_64;
double sign(unsigned bits) { return bits & 1 ? 1. : -1.; }
double sq(double x) { return x * x; }

struct Point { double x, y, z; };
Point update(Point v, double h, double a, double b) {
    auto [x,y,z] = v;
    const double p = x*y-a, q = 1+(x+y), u = q*z-b;
    return {x-h*(y*p+z*u), y-h*(x*p+z*u), z-h*q*u};
}

void crossing(int k) {
    const double h = 1./k, a = .125, T = .5, hit = std::log1p(2*a);
    const int n = k*k/2, trials = 16;
    double sum = 0, anchor = 0, delay = 0, worst = 0;
    int passed = 0, changed = 0, mirrored = 0;
    for (int i=0;i<trials;++i) {
        RNG rng(7171+i);
        Point x{a,0,0}, y{0,a,0}, o{};
        double first = T;
        for (int j=1;j<=n;++j) {
            unsigned bits = rng();
            double r = sign(bits), s = sign(bits>>1);
            x = update(x,h,r,s); y = update(y,h,r,s); o = update(o,h,r,s);
            if (x.x <= x.y || o.x != o.y) ++changed;
            if (y.x != x.y || y.y != x.x || y.z != x.z) ++mirrored;
            if (x.x+x.y <= 0 && first == T) first = j*h*h;
            if (j % k == 0) {
                double expected = (a+.5)*std::exp(-j*h*h)-.5;
                worst = std::max(worst,std::hypot(x.x-std::max(expected,0.),x.y-std::min(expected,0.)));
            }
        }
        sum += sq(x.x)+sq(x.y-((a+.5)*std::exp(-T)-.5));
        anchor += sq(o.x)+sq(o.y);
        delay += std::abs(first-hit);
        passed += x.y < 0 && std::abs(x.y) > std::abs(x.x);
    }
    std::printf("cross 1/%d exit %d/%d sign-errors %d swap-errors %d terminal-rms %.7f fresh-rms %.7f hit-mae %.7f grid-max %.7f\n",
        k,passed,trials,changed,mirrored,std::sqrt(sum/trials),std::sqrt(anchor/trials),delay/trials,worst);
}

// M=H=3, N=4, Phi=e1 e1^T. Additional A columns are orthogonal to
// the two active vectors, so the entire projected ODE reduces to this field.
struct Pair { double a[3][3]{}, b[4][3]{}; };
Pair start(int rank) {
    Pair x{};
    x.a[0][0] = 1.25; x.b[0][0] = .8;
    if (rank < 3) x.a[1][0] = .4;
    if (rank >= 2) x.a[2][1] = .7;
    if (rank == 3) x.a[1][2] = .55;
    return x;
}
Pair drift(Pair x) {
    double d=0;
    for (int i=0;i<3;++i) d += sq(x.a[i][0])+sq(x.b[0][i]);
    Pair v{};
    for (int i=0;i<3;++i) {
        v.a[i][0] = -2*x.a[i][0]+3.5*x.b[0][i]/d;
        v.b[0][i] = -1.5*x.b[0][i]+3.5*x.a[i][0]/d;
        for (int j=1;j<3;++j) v.a[i][j] = -2*x.a[i][j];
    }
    return v;
}
Pair add(Pair x, Pair y, double c) {
    for (int i=0;i<3;++i) for(int j=0;j<3;++j) x.a[i][j]+=c*y.a[i][j];
    for (int i=0;i<4;++i) for(int j=0;j<3;++j) x.b[i][j]+=c*y.b[i][j];
    return x;
}
Pair reference(int rank, double time) {
    Pair x=start(rank);
    double h=time/1024;
    for (int i=0;i<1024;++i) {
        Pair a=drift(x), b=drift(add(x,a,h/2)), c=drift(add(x,b,h/2)), d=drift(add(x,c,h));
        x=add(add(add(add(x,a,h/6),b,h/3),c,h/3),d,h/6);
    }
    return x;
}
void step(Pair &x, unsigned bits, double h) {
    Pair v{};
    for (int i=0;i<4;++i) for (int j=0;j<3;++j) {
        double r = -(i==0 && j==0) - sign(bits);
        bits >>= 1;
        for (int l=0;l<3;++l) r += x.b[i][l]*x.a[l][j];
        for (int l=0;l<3;++l) {
            v.a[l][j] -= x.b[i][l]*r;
            v.b[i][l] -= x.a[l][j]*r;
        }
    }
    x=add(x,v,h);
}

double diff2(Pair x, Pair y) {
    double err=0;
    for (int i=0;i<3;++i) for (int j=0;j<3;++j) err+=sq(x.a[i][j]-y.a[i][j]);
    for (int i=0;i<4;++i) for (int j=0;j<3;++j) err+=sq(x.b[i][j]-y.b[i][j]);
    return err;
}
void matrix(int rank, int k) {
    constexpr int trials=32;
    Pair target=reference(rank,.25), pulse=reference(rank,.5);
    double err=0, err2=0, dist=0;
    for(int i=0;i<trials;++i) {
        RNG rng(371+i);
        Pair x=start(rank), y=x;
        for(int j=0;j<k*k/4;++j) {
            unsigned bits=rng();
            step(x,bits,1./k);
            if (j%2==0) step(y,bits,2./k); // matching cumulative step, double squared step
        }
        err+=diff2(x,target); err2+=diff2(y,pulse); dist+=diff2(x,y);
    }
    std::printf("factor %d,1 1/%d flat-rms %.7f pulse-rms %.7f gap-rms %.7f limit-gap %.7f\n",
        rank,k,std::sqrt(err/trials),std::sqrt(err2/trials),std::sqrt(dist/trials),std::sqrt(diff2(target,pulse)));
}
int main() {
    for (int rank : {1,2,3}) for (int k : {128,256,512,1024}) matrix(rank,k);
    for (int k : {512,1024,2048,4096,8192}) crossing(k);
}
