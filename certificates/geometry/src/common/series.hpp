#pragma once
#include "profiles.hpp"

using Box=Interval;
inline bool zero(const Box& value){return value.lo==0 && value.hi==0;}
#ifndef SPLINE_JET_ORDER
#define SPLINE_JET_ORDER 7
#endif
inline constexpr int input_order=SPLINE_JET_ORDER;
static_assert(input_order>=5 && input_order<=9);
inline int order=input_order;
struct Series {
    Box term[input_order+1][input_order+1];
    Series(long value=0){term[0][0]=value;}
    Series(Box value){term[0][0]=value;}
    Box val() const{return term[0][0];}
};
inline Series operator+(Series left,const Series& right){
    for(int degree=0;degree<=order;++degree) for(int row=0;row<=degree;++row) left.term[row][degree-row]=left.term[row][degree-row]+right.term[row][degree-row];
    return left;
}
inline Series operator-(Series input){
    for(int row=0;row<=order;++row) for(int col=0;col<=order-row;++col) input.term[row][col]=-input.term[row][col];
    return input;
}
inline Series operator-(Series left,const Series& right){return left+(-right);}
inline Series operator*(const Series& left,const Series& right){
    Series out;
    for(int row=0;row<=order;++row) for(int col=0;col<=order-row;++col){
        auto& coeff=left.term[row][col]; if(zero(coeff)) continue;
        for(int rr=0;rr<=order-row-col;++rr) for(int cc=0;cc<=order-row-col-rr;++cc){
            auto& other=right.term[rr][cc]; if(zero(other)) continue;
            auto& value=out.term[row+rr][col+cc]; value=value+coeff*other;
        }
    }
    return out;
}
inline Series compose_series(const Series& arg,const std::vector<Box>& coefficients){
    Series delta=arg;delta.term[0][0]=0;
    Series out=coefficients.back();
    for(int index=int(coefficients.size())-2;index>=0;--index) out=out*delta+Series(coefficients[index]);
    return out;
}
inline Series power(const Series& input,int twice_exponent){
    std::vector<Box> coef(order+1); coef[0]=Box(1)/(twice_exponent==-1?root(input.val()):input.val());
    for(int index=1;index<=order;++index) coef[index]=coef[index-1]*Box(twice_exponent-2*(index-1))/(Box(2*index)*input.val());
    return compose_series(input,coef);
}
inline Series operator/(const Series& left,const Series& right){return left*power(right,-2);}
inline Series sq(const Series& value){auto out=value*value;out.term[0][0]=square(value.val());return out;}
inline Series ds(const Series& input){Series out; for(int row=0;row<input_order;++row) for(int col=0;col<input_order-row;++col) out.term[row][col]=(row+1)*input.term[row+1][col];return out;}
inline Series dv(const Series& input){Series out; for(int row=0;row<input_order;++row) for(int col=0;col<input_order-row;++col) out.term[row][col]=(col+1)*input.term[row][col+1];return out;}
inline constexpr auto binomials=[](){
    std::array<std::array<long,input_order+1>,input_order+1> table{};
    table[0][0]=1;
    for(int degree=1;degree<=input_order;++degree){
        table[degree][0]=1;
        for(int index=1;index<=degree;++index) table[degree][index]=table[degree-1][index-1]+table[degree-1][index];
    }
    return table;
}();
struct Centering {
    int mode=0;
    size_t index=0;
    Box sm,vm,radial_steps[input_order+1],angular_steps[input_order+1];
    std::vector<Series> centers;
    void record(){mode=1;centers.clear();}
    void enclose(){index=0;mode=2;}
    void coordinates(Box s,Box v){
        if(mode==1){sm=s;vm=v;}
        if(mode==2){
            radial_steps[0]=angular_steps[0]=1;
            radial_steps[1]=s-sm;angular_steps[1]=v-vm;
            for(int degree=2;degree<=input_order;++degree){
                radial_steps[degree]=degree%2 ? radial_steps[degree-1]*radial_steps[1] : square(radial_steps[degree/2]);
                angular_steps[degree]=degree%2 ? angular_steps[degree-1]*angular_steps[1] : square(angular_steps[degree/2]);
            }
        }
    }
    void tighten(Series& jet){
        if(mode==1){centers.push_back(jet);return;}
        if(mode!=2)return;
        const auto& center=centers.at(index++);
        for(int degree=order-1;degree>=0;--degree)for(int row=0;row<=degree;++row){
            int col=degree-row;
            Box polynomial=center.term[row][col];
            auto& value=jet.term[row][col];
            for(int total=1;total<=order-degree;++total){
                Box remainder;
                for(int rr=0;rr<=total;++rr){
                    int cc=total-rr;
                    Box weight=(binomials[row+rr][rr]*binomials[col+cc][cc])*radial_steps[rr]*angular_steps[cc];
                    remainder=remainder+weight*jet.term[row+rr][col+cc];
                }
                value=Box::intersect(value,polynomial+remainder);
                if(total<order-degree)for(int rr=0;rr<=total;++rr){
                    int cc=total-rr;
                    polynomial=polynomial+(binomials[row+rr][rr]*binomials[col+cc][cc])*radial_steps[rr]*angular_steps[cc]*center.term[row+rr][col+cc];
                }
            }
        }
    }
};
inline Centering centered;
template<class... Jets>void tighten(Jets&... jets){(centered.tighten(jets),...);}
inline Series trig_even(const Series& input,int offset){
    if(input.val().abs_upper()>Box(1).hi) throw Unresolved{};
    std::vector<Box> coefficients(order+1);
    for(int deriv=0;deriv<=order;++deriv){
        Box value(0);mpz_class factorial=1,binomial=1;
        std::array<Box,22> terms;
        for(int index=0;index<=21;++index){
            if(index>0) factorial*=(2*index+offset)*(2*index+offset-1);
            if(index<deriv) continue;
            if(index>deriv) {binomial*=index;binomial/=index-deriv;}
            terms[index]=Box::rational(mpq_class(index%2?-binomial:binomial,factorial));
        }
        Box tail=2*Box(terms[21].abs_upper(),terms[21].abs_upper());value=Box::hull(-tail,tail);
        for(int index=20;index>=deriv;--index) value=terms[index]+value*input.val();
        coefficients[deriv]=value;
    }
    return compose_series(input,coefficients);
}
