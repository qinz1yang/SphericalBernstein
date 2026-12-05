#pragma once
#include <cfenv>
#include <cmath>
#include <emmintrin.h>
#include <limits>

namespace fast {
#include "binary.inc"
struct Series {
    Binary coef[5][5]{};
    Series(long value=0){coef[0][0]=Binary(value);}
    Series(Binary value){coef[0][0]=value;}
    Binary val() const{return coef[0][0];}
};
int order=4;
Series operator-(Series value){
    for(int row=0;row<=order;++row) for(int col=0;row+col<=order;++col) value.coef[row][col]=-value.coef[row][col];
    return value;
}
Series operator+(Series left,const Series& right){
    for(int row=0;row<=order;++row) for(int col=0;row+col<=order;++col) left.coef[row][col]=left.coef[row][col]+right.coef[row][col];
    return left;
}
Series operator-(Series left,const Series& right){return left+(-right);}
Series operator*(const Series& left,const Series& right){
    Series result;
    for(int row=0;row<=order;++row) for(int col=0;row+col<=order;++col){
        auto first=left.coef[row][col];
        if(!first.lo && !first.hi) continue;
        for(int rr=0;rr<=order-row-col;++rr) for(int cc=0;cc<=order-row-col-rr;++cc){
            auto second=right.coef[rr][cc];
            if(!second.lo && !second.hi) continue;
            auto& value=result.coef[row+rr][col+cc];value=value+first*second;
        }
    }
    return result;
}
Series sq(const Series& value){auto result=value*value;result.coef[0][0]=square(value.val());return result;}
Series derivative(const Series& value,int axis){
    Series result;
    for(int row=0;row<4;++row) for(int col=0;col<4-row;++col)
        result.coef[row][col]=Binary(axis?col+1:row+1)*value.coef[row+!axis][col+axis];
    return result;
}
Series ds(const Series& value){return derivative(value,0);}
Series dv(const Series& value){return derivative(value,1);}
Series compose(Series input,const std::array<Binary,5>& weights){
    input.coef[0][0]=0;
    Series result=weights[order];
    for(int index=order-1;index>=0;--index) result=result*input+Series(weights[index]);
    return result;
}
Series power(const Series& value,int exponent){
    Binary center=value.val();
    std::array<Binary,5> weights;
    weights[0]=Binary(1)/(exponent==-1?root(center):center);
    for(int index=1;index<=order;++index) weights[index]=weights[index-1]*Binary(exponent-2*(index-1))/(Binary(2*index)*center);
    return compose(value,weights);
}
Series operator/(const Series& left,const Series& right){return left*power(right,-2);}
using TrigTable=std::array<std::array<std::array<Binary,22>,5>,2>;
TrigTable trig_basis(){
    TrigTable table;
    for(int offset=0;offset<2;++offset) for(int deriv=0;deriv<=4;++deriv){
        mpz_class factorial=1,binomial=1;
        for(int index=0;index<=21;++index){
            if(index) factorial*=(2*index+offset)*(2*index+offset-1);
            if(index<deriv) continue;
            if(index>deriv){binomial*=index;binomial/=index-deriv;}
            table[offset][deriv][index]=Binary(Box::rational(mpq_class(index%2?-binomial:binomial,factorial)));
        }
    }
    return table;
}
Series trig_even(const Series& input,int offset){
    static const auto table=trig_basis();
    Binary center=input.val();
    if(center.lo < -1 || center.hi > 1) throw Unresolved{};
    std::array<Binary,5> weights;
    for(int deriv=0;deriv<=order;++deriv){
        const auto& terms=table[offset][deriv];
        double tail=2*std::max(-terms[21].lo,terms[21].hi);
        Binary value(-tail,tail);
        for(int index=20;index>=deriv;--index) value=terms[index]+center*value;
        weights[deriv]=value;
    }
    return compose(input,weights);
}
template<class... Jets> void tighten(Jets&...){}
#include "chart.inc"
#include "point-compact.inc"

using Jet=std::array<Binary,5>;
using Table=std::vector<Jet>;
Table convert(const std::vector<point::Jet4>& table){
    Table result(table.size());
    for(size_t row=0;row<table.size();++row) for(int index=0;index<5;++index) result[row][index]=Binary(table[row][index]);
    return result;
}
struct Data {
    Table shift,seed,fit;
    Series height;
    template<class Source> explicit Data(const Source& input):shift(convert(input.shift)),seed(convert(input.seed)),fit(convert(input.fit)){}
    explicit Data(const point::Radial& input):shift(convert(input.shift)),seed(convert(input.seed)),fit(convert(input.fit)){
        for(int deriv=0;deriv<=4;++deriv) height.coef[deriv][0]=Binary(input.height.term[deriv][0]);
    }
};
Series contract(const Table& radial,const Table& angular){
    Series result;
    for(size_t band=0;band<radial.size();++band) for(int row=0;row<=4;++row) for(int col=0;row+col<=4;++col)
        result.coef[row][col]=result.coef[row][col]+radial[band][row]*angular[band][col];
    return result;
}
std::array<Binary,3> values(const Data& row,const Data& col,Binary sb,Binary vb,Binary parameter){
    order=4;
    Series rad=sb,angle=vb;rad.coef[1][0]=1;angle.coef[0][1]=1;
    auto chart=graph_chart(rad,angle,row.height,contract(row.shift,col.shift),contract(row.seed,col.seed)+contract(row.fit,col.fit));
    auto factor=compact(rad,angle,chart,Series(parameter));
    return {factor.val(),factor.val()+Binary(2)*sb*factor.coef[1][0],Binary(3)*(factor.val()+Binary(2)*vb*factor.coef[0][1])};
}
}
