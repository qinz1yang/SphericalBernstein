#pragma once
#include "affine.hpp"

template<class T> struct Change {
    T base, delta;
    Change(int number=0):base(number) {}
    Change(T number):base(number) {}
    Change(T before,T difference):base(before),delta(difference) {}
    T after() const {return base+delta;}
    friend Change operator-(Change a) {return {-a.base,-a.delta};}
    friend Change operator+(Change a,Change b) {return {a.base+b.base,a.delta+b.delta};}
    friend Change operator-(Change a,Change b) {return a+(-b);}
    friend Change operator*(Change a,Change b) {return {a.base*b.base,a.delta*b.after()+a.base*b.delta};}
    friend Change square(Change a) {return {square(a.base),a.delta*(2*a.base+a.delta)};}
    friend Change operator/(Change a,Change b) {auto base=a.base/b.base;return {base,(a.delta-base*b.delta)/b.after()};}
    friend Change root(Change a) {auto base=root(a.base);return {base,a.delta/(root(a.after())+base)};}
};

template<class T> struct Jet2 {
    T value{},rs{},av{},rr{},ra{},aa{};
    Jet2(int number=0):value(number) {}
    Jet2(T val,T first=0,T second=0,T radial=0,T mixed=0,T angular=0):value(val),rs(first),av(second),rr(radial),ra(mixed),aa(angular) {}
    friend Jet2 operator-(const Jet2& a) {return {-a.value,-a.rs,-a.av,-a.rr,-a.ra,-a.aa};}
    friend Jet2 operator+(const Jet2& a,const Jet2& b) {return {a.value+b.value,a.rs+b.rs,a.av+b.av,a.rr+b.rr,a.ra+b.ra,a.aa+b.aa};}
    friend Jet2 operator-(const Jet2& a,const Jet2& b) {return a+(-b);}
    friend Jet2 operator*(const Jet2& a,const Jet2& b) {
        return {a.value*b.value,a.rs*b.value+a.value*b.rs,a.av*b.value+a.value*b.av,
                a.rr*b.value+2*a.rs*b.rs+a.value*b.rr,a.ra*b.value+a.rs*b.av+a.av*b.rs+a.value*b.ra,
                a.aa*b.value+2*a.av*b.av+a.value*b.aa};
    }
    friend Jet2 compose(const Jet2& a,T value,T first,T second) {
        return {value,first*a.rs,first*a.av,first*a.rr+second*square(a.rs),first*a.ra+second*a.rs*a.av,first*a.aa+second*square(a.av)};
    }
    friend Jet2 square(const Jet2& a) {return compose(a,square(a.value),2*a.value,2);}
    friend Jet2 root(const Jet2& a) {auto val=root(a.value);return compose(a,val,T(1)/(2*val),T(-1)/(4*val*a.value));}
    friend Jet2 operator/(const Jet2& a,const Jet2& b) {
        auto val=T(1)/b.value;
        return a*compose(b,val,-square(val),2*square(val)*val);
    }
};
using Field=Jet2<Binary>;
template<class T> Jet2<Change<T>> vary(Jet2<T> before,Jet2<T> diff) {
    return {{before.value,diff.value},{before.rs,diff.rs},{before.av,diff.av},{before.rr,diff.rr},{before.ra,diff.ra},{before.aa,diff.aa}};
}
template<class T> Jet2<T> circular(Jet2<T> arg,int offset) {
    if(enclosure(arg.value).lo<0 || enclosure(arg.value).hi>1) throw Unresolved{};
    std::array<Binary,10> coefficients;
    Binary factorial=1;
    for(int index=0;index<10;++index) {
        if(index) factorial=factorial*(2*index+offset)*(2*index+offset-1);
        coefficients[index]=Binary(index%2 ? -1 : 1)/factorial;
    }
    std::array<T,3> bounds;
    for(int order=0;order<=2;++order) {
        auto error=2*coefficients[9]*128;
        T result(Binary(error.lo,-error.lo));
        for(int index=8;index>=order;--index) result=result*arg.value+T(coefficients[index])*(order==0 ? 1 : (order==1 ? index : index*(index-1)));
        bounds[order]=result;
    }
    return compose(arg,bounds[0],bounds[1],bounds[2]);
}
