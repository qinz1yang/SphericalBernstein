#pragma once
#include <cstdint>

namespace fixed_interval {
using Signed = __int128;
using Unsigned = unsigned __int128;
constexpr int precision = 94;

Unsigned absolute(Signed value) {return value < 0 ? Unsigned(-value) : Unsigned(value);}
int bit_length(Unsigned value) {
    uint64_t high = uint64_t(value >> 64);
    if (high) return 128 - __builtin_clzll(high);
    return value ? 64 - __builtin_clzll(uint64_t(value)) : 0;
}

Signed quotient(Signed value, int shift, bool upper) {
    if (shift == 0 || value == 0) return value;
    auto magnitude = absolute(value);
    Unsigned truncated = shift < 128 ? magnitude >> shift : 0;
    bool inexact = shift >= 128 || (truncated << shift) != magnitude;
    truncated += inexact && (upper == (value > 0));
    return value < 0 ? -Signed(truncated) : Signed(truncated);
}

mpz_class integer(Signed value) {
    Unsigned magnitude = absolute(value);
    uint64_t limbs[2]{uint64_t(magnitude),uint64_t(magnitude >> 64)};
    mpz_class result;
    mpz_import(result.get_mpz_t(),2,-1,sizeof(uint64_t),0,0,limbs);
    return value < 0 ? -result : result;
}

Signed narrow(const mpz_class& value) {
    if (mpz_sizeinbase(value.get_mpz_t(),2)>100) throw std::logic_error("Fixed interval integer overflow");
    uint64_t limbs[2]{};
    mpz_export(limbs,nullptr,-1,sizeof(uint64_t),0,0,value.get_mpz_t());
    Signed result = Signed((Unsigned(limbs[1])<<64) | limbs[0]);
    return value < 0 ? -result : result;
}

Signed product(Signed left, Signed right, bool upper) {
    constexpr Unsigned mask = (Unsigned(1)<<48)-1;
    auto first=absolute(left), second=absolute(right);
    Unsigned low=(first&mask)*(second&mask);
    Unsigned mixed=(first>>48)*(second&mask)+(second>>48)*(first&mask)+(low>>48);
    Unsigned high=(first>>48)*(second>>48)+(mixed>>48);
    bool negative=(left<0)!=(right<0);
    if (((low|mixed)&mask) && (upper!=negative)) ++high;
    return negative ? -Signed(high) : Signed(high);
}

struct Fixed {
    Signed lo=0, hi=0;
    int exponent=0;

    Fixed(long value=0) : Fixed(value,value,0) {}
    Fixed(Signed lower, Signed upper, int scale) : lo(lower), hi(upper), exponent(scale) {
        int bits=bit_length(std::max(absolute(lo),absolute(hi)));
        if (!bits) {exponent=0;return;}
        int shift=bits-precision;
        if (shift>0) {lo=quotient(lo,shift,false);hi=quotient(hi,shift,true);}
        if (shift<0) {auto factor=Signed(Unsigned(1)<<-shift);lo*=factor;hi*=factor;}
        exponent+=shift;
        if (exponent < -100000 || exponent > 100000) throw Unresolved{};
    }
    explicit Fixed(const ::Box& value) {
        mpz_class largest=value.abs_upper();
        int shift=std::max(0,int(mpz_sizeinbase(largest.get_mpz_t(),2))-precision);
        *this=Fixed(narrow(value.lo>>shift),narrow(-((-value.hi)>>shift)),shift-int(::Box::bits));
    }
    ::Box box() const {
        int shift=exponent+int(::Box::bits);
        auto lower=integer(lo), upper=integer(hi);
        if (shift>=0) return {lower<<shift,upper<<shift};
        return {lower>>-shift,-((-upper)>>-shift)};
    }
    friend Fixed operator-(Fixed value) {auto lower=value.lo;value.lo=-value.hi;value.hi=-lower;return value;}
    friend Fixed operator+(Fixed left, Fixed right) {
        if (!left.lo && !left.hi) return right;
        if (!right.lo && !right.hi) return left;
        if (left.exponent<right.exponent) std::swap(left,right);
        int shift=left.exponent-right.exponent;
        return {left.lo+quotient(right.lo,shift,false),left.hi+quotient(right.hi,shift,true),left.exponent};
    }
    friend Fixed operator-(Fixed left, Fixed right) {return left+(-right);}
    friend Fixed operator*(Fixed left, Fixed right) {
        if ((!left.lo && !left.hi) || (!right.lo && !right.hi)) return {};
        int scale=left.exponent+right.exponent+96;
        if (left.hi<0) {left=-left;right=-right;}
        if (left.lo<0 && (right.lo>=0 || right.hi<=0)) std::swap(left,right);
        if (left.hi<0) {left=-left;right=-right;}
        if (left.lo>=0) {
            Signed lower=product(right.lo<0?left.hi:left.lo,right.lo,false);
            Signed upper=product(right.hi>0?left.hi:left.lo,right.hi,true);
            return {lower,upper,scale};
        }
        return {std::min(product(left.lo,right.hi,false),product(left.hi,right.lo,false)),
                std::max(product(left.lo,right.lo,true),product(left.hi,right.hi,true)),scale};
    }
    friend Fixed operator/(Fixed left, Fixed right) {
        if (right.lo<=0) throw Unresolved{};
        int shift=precision+bit_length(Unsigned(right.lo));
        mpz_class numerator=mpz_class(1)<<shift;
        mpz_class lower=numerator/integer(right.hi);
        mpz_class upper=-::Box::floor_div(-numerator,integer(right.lo));
        return left*Fixed(narrow(lower),narrow(upper),-shift-right.exponent);
    }
    friend Fixed square(Fixed value) {
        auto result=value*value;
        if (result.lo<0) result.lo=0;
        return result;
    }
    friend Fixed root(Fixed value) {
        if (value.lo<0) throw Unresolved{};
        if (value.hi==0) return {};
        int power=value.exponent+bit_length(Unsigned(value.hi))-1;
        int scale=(power>=0?power/2:-((-power+1)/2))-(precision-1);
        int shift=value.exponent-2*scale;
        if (shift<0) throw std::logic_error("Fixed root normalization");
        mpz_class low_input=integer(value.lo)<<shift,high_input=integer(value.hi)<<shift,lower,upper;
        mpz_sqrt(lower.get_mpz_t(),low_input.get_mpz_t());
        mpz_sqrt(upper.get_mpz_t(),high_input.get_mpz_t());
        if (upper*upper<high_input) ++upper;
        return {narrow(lower),narrow(upper),scale};
    }
};

#include "fixed-series.inc"
Series trig_even(const Series& input,int offset) {
    static const auto table=[] {
        std::array<std::array<std::array<Fixed,22>,5>,2> coefficients;
        for (int parity=0;parity<2;++parity) for (int deriv=0;deriv<=4;++deriv) {
            mpz_class factorial=1,binomial=1;
            for (int term=0;term<=21;++term) {
                if(term) factorial*=(2*term+parity)*(2*term+parity-1);
                if(term<deriv) continue;
                if(term>deriv) {binomial*=term;binomial/=term-deriv;}
                coefficients[parity][deriv][term]=Fixed(::Box::rational(mpq_class(term%2?-binomial:binomial,factorial)));
            }
        }
        return coefficients;
    }();
    auto center=input.val();
    if(center.box().abs_upper()>::Box(1).hi) throw Unresolved{};
    std::array<Fixed,5> weights;
    for(int deriv=0;deriv<=order;++deriv) {
        const auto& coefficients=table[offset][deriv];
        auto last=coefficients[21];
        auto extent=Signed(std::max(absolute(last.lo),absolute(last.hi)));
        Fixed value(-extent,extent,last.exponent+1);
        for(int term=20;term>=deriv;--term) value=coefficients[term]+center*value;
        weights[deriv]=value;
    }
    return compose(input,weights);
}
template<class... Jets> void tighten(Jets&...) {}
#include "chart.inc"
#include "point-compact.inc"

using Jet=std::array<Fixed,4>;
using Table=std::vector<Jet>;
Table convert(const std::vector<point::Jet4>& values) {
    Table result(values.size());
    for(size_t band=0;band<values.size();++band) for(int deriv=0;deriv<=3;++deriv) result[band][deriv]=Fixed(values[band][deriv]);
    return result;
}
struct Data {
    Table shift,seed,fit;
    Series height;
    template<class Source> explicit Data(const Source& source):shift(convert(source.shift)),seed(convert(source.seed)),fit(convert(source.fit)) {}
    explicit Data(const point::Radial& source):shift(convert(source.shift)),seed(convert(source.seed)),fit(convert(source.fit)) {
        for(int deriv=0;deriv<=3;++deriv) height.coef[deriv][0]=Fixed(source.height.term[deriv][0]);
    }
};
Series contract(const Table& radial,const Table& angular) {
    Series result;
    for(size_t band=0;band<radial.size();++band) for(int row=0;row<=3;++row) for(int col=0;row+col<=3;++col)
        result.coef[row][col]=result.coef[row][col]+radial[band][row]*angular[band][col];
    return result;
}
::Box scalar(const Data& row,const Data& col,Fixed sb,Fixed vb,Fixed parameter) {
    order=3;
    Series radial=sb,angle=vb;radial.coef[1][0]=1;angle.coef[0][1]=1;
    auto chart=graph_chart(radial,angle,row.height,contract(row.shift,col.shift),contract(row.seed,col.seed)+contract(row.fit,col.fit));
    return compact(radial,angle,chart,Series(parameter)).val().box();
}
}
