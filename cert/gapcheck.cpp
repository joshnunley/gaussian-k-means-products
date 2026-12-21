// Gaussian simplex threshold. Compile with -std=c++17 -O3 -ffp-contract=off.
#include "interval.hpp"

// Orthant probability and its derivatives in the angle variable.
I arcs(I x) {
    assert(x.mag() < .34);
    I v(1,1);
    for (int i=19; i>=1; --i)
        v=1+sqr(x)*v*((2*i-1)*(2*i-1))/(2*i*(2*i+1));
    return x*v;
}
void four(){
    const int n=1024;
    I P=.25+arcs(I(1)/3)/(2*pi);
    I A=sqr(P),B=A,step=pi/(2*n);
    double low=1;
    for(int j=0;j<n;j++){
        I c,s,x=step*I(j+.5,.5);
        cs(x,c,s);
        I y=sqr(s),dy=2*s*c,D=3-y,T=root(4-y),W=root(9-y);
        I a=.25+x/(2*pi),b=.25-arcs(s/3)/(2*pi);
        I da=I(1)/(2*pi),db=-c/(2*pi*W);
        I F=(1+y)*W*b-2*root(2)*s*P;
        I dF=dy*(W*b-(1+y)*b/(2*W))+(1+y)*W*db-2*root(2)*c*P;
        I Ap=(a+c*b/W)/pi,Bp=(F/D-c*a)/(T*2*pi);
        I App=(da+(-s*b+c*db+c*b*dy/(2*sqr(W)))/W)/pi;
        I Bpp=Bp*dy/(2*sqr(T))+(dF/D+F*dy/sqr(D)+s*a-c*da)/(T*2*pi);
        I t=step*I(.5,.5),U=A+t*Ap,V=B+t*Bp;
        I m=2*c/T,mp=-6*s/(T*sqr(T)),mpp=-6*c*(4+2*y)/(T*sqr(sqr(T)));
        I H=U+m*V,dH=Ap+mp*V+m*Bp,ddH=App+mpp*V+2*mp*Bp+m*Bpp;
        I result=(2+y)*sqr(H)+sqr(c)*(2*H*ddH-3*sqr(dH));
        low=min(low,result.lo());
        A=A+step*Ap;
        B=B+step*Bp;
    }
    printf("Four centers. Angular test lower bound %.9f\n",low);
    assert(low>.0108);
}
// Taylor polynomials of degree 18 on 160 equal intervals in [-10,10].
struct Pol {
    array<I,19> a{};
    Pol(I x=0){a[0]=x;}
    I &operator[](int i){return a[i];}
    I integral(){
        I s=0;
        for(int j=18;j>=0;j-=2) s=s/256+a[j]/(j+1);
        return s/8;
    }
};
Pol operator*(Pol a,Pol b){
    Pol c;
    for(int j=0;j<=18;j++) for(int i=0;i<=j;i++) c[j]=c[j]+a[i]*b[j-i];
    return c;
}
Pol operator-(Pol a,Pol b){
    for(int i=0;i<=18;i++) a[i]=a[i]-b[i];
    return a;
}
const int fac[]={1,1,2,6,24,120,720,5040,40320};
I coeff[9][6]{},mean1[19]{},mean2[19]{};
void rec(int k,int rem,int lo,int cnt,int free,int mult,I weight,Pol Q,
         Pol *h,Pol *g,int degree,Pol *W,I *pool,int &idx){
    if(rem==0){
        weight=weight/fac[mult];
        for(int d=0;d+degree<=5;d++){
            if(!d && !degree) continue;
            I &J=pool[idx++];
            if(h){
                J=J+(Q*h[d]*W[free]).integral();
            }else{
                I val=J+I(0,3e-14);
                coeff[k][degree+d]=coeff[k][degree+d]+
                    sqr(val)*weight*fac[k-1]/fac[free]/fac[d];
            }
        }
        return;
    }
    for(int j=lo;j<=rem;j++) if(free>0)
        rec(k,rem-j,j,cnt+1,free-1,j==lo?mult+1:1,
            weight/fac[j]/(j==lo?1:fac[mult]),h?Q*g[j]:Pol(),
            h,g,degree,W,pool,idx);
}
void sums(){
    I pool[512]{};
    for(int p=0;p<=160;p++){
        Pol W[19],h[6],g[6],pdf,x;
        bool data=p<160;
        if(data){
            double m=(2*p-159)/16.;
            x[0]=m; x[1]=1; h[0]=Pol(I(1)); h[1]=x;
            for(int j=2;j<=5;j++)h[j]=x*h[j-1]-Pol(I(j-1))*h[j-2];
            if(abs(m)<8.9) pdf[0]=f0*ex(m*m/2);
            else pdf[0]=I(0,3e-18);
            pdf[1]=-m*pdf[0];
            for(int j=2;j<=18;j++) pdf[j]=(-m*pdf[j-1]-pdf[j-2])/j;
            I v(1,1);
            for(int j=120;j>=1;j--) v=1+sqr(m)*v/(2*j+1);
            if(abs(m)<8.9)g[0][0]=.5+pdf[0]*m*v;
            else g[0][0]=I(m<0?0:1,1e-17);
            for(int j=1;j<=18;j++)g[0][j]=pdf[j-1]/j;
            for(int j=1;j<=5;j++)g[j]=Pol()-pdf*h[j-1];
            W[0]=pdf;
            for(int j=1;j<=17;j++)W[j]=W[j-1]*g[0];
            for(int k=5;k<=18;k++){
                mean1[k]=mean1[k]+k*(x*W[k-1]).integral();
                mean2[k]=mean2[k]+k*(h[2]*W[k-1]).integral();
            }
        }
        int idx=0;
        for(int k=5;k<=8;k++) for(int d=0;d<=5;d++)
            rec(k,d,1,0,k-1,0,I(1),Pol(I(1)),data?h:nullptr,
                g,d,W,pool,idx);
        assert(idx<512);
    }
    for(int k=5;k<=18;k++){
        I a=mean1[k]+I(0,3e-14),b=mean2[k]+I(0,3e-14);
        I h=k*sqr(a)/((k-1)*(k-1)),alpha=k*sqr(b/a)/(2*(k-2));
        printf("k = %2d. h0",k); h.out();printf(" alpha");alpha.out();
        if(k>=9)assert((h+alpha).lo()>1.021);
        if(k==18)assert((b/a).lo()>1.426);
        if(k<9){
            constexpr double table[4][5] = {
                {.422652,.394356,.108269,.131466,.057386},
                {.385395,.487581,.117523,.147850,.070856},
                {.355520,.570120,.133591,.158698,.086963},
                {.330880,.644318,.154490,.166005,.104201}};
            assert((h-table[k-5][0]).mag()<.000000999);
            assert((alpha-table[k-5][1]).mag()<.000000999);
            printf(" coefficients");
            for(int j=1;j<=5;j++){
                I a=coeff[k][j]/coeff[k][1];a.out();
                if(j>=2)assert((a-table[k-5][j-1]).mag()<.000000999);
            }
        }
        puts("");
    }
}
int main(){
    assert(std::fegetround()==FE_TONEAREST);
    four();sums();
    return 0;
}
