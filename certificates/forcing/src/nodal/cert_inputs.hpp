#pragma once
#include "collar_bounds.hpp"

#ifndef TENSOR_DEGREE
#define TENSOR_DEGREE 13
#endif
inline constexpr int tensor_degree=TENSOR_DEGREE;
static_assert(tensor_degree>=3 && tensor_degree<=18);
inline Box read_wide(std::istream& input) {
    mpz_class mantissa;
    int exponent;
    if (!(input>>mantissa>>exponent) || abs(mantissa)>=(mpz_class(1)<<113) || exponent < -16606 || exponent>16383)
        throw std::runtime_error("Invalid wide dyadic");
    int shift=exponent+int(Box::bits);
    if(shift>=0) {mantissa<<=shift;return {mantissa,mantissa};}
    return {mantissa>>-shift,-((-mantissa)>>-shift)};
}
inline Box cosine_knot(int index,int count){
    if(index==0) return 1;
    if(2*index>count) return -cosine_knot(count-index,count);
    if(2*index==count) return 0;
    if(count==3 && index==1) return Box(1)/Box(2);
    if(count%2) throw std::runtime_error("Unsupported exact knot");
    return root((1+cosine_knot(index,count/2))/Box(2));
}
inline std::vector<Box> knots(int count){
    std::vector<Box> out(tensor_degree,0);
    for(int index=0;index<=count;++index) out.push_back((1-cosine_knot(index,count))/Box(2));
    out.insert(out.end(),tensor_degree,Box(1));return out;
}
inline std::vector<Series> poly_rows(const Series& argument,const std::vector<std::vector<Box>>& rows){
    int degree=0;for(const auto& row:rows) degree=std::max(degree,int(row.size()-1));
    const mpz_class middle=(argument.val().lo+argument.val().hi)/2;
    const Box center(middle,middle),offset=argument.val()-center;
    std::vector<std::vector<Box>> values(degree+1,std::vector<Box>(degree+1));
    values[0][0]=1;
    if(degree){values[1][0]=2*center-1;values[1][1]=2;}
    for(int index=2;index<=degree;++index)for(int deriv=0;deriv<=index;++deriv){
        values[index][deriv]=2*(2*center-1)*values[index-1][deriv]-values[index-2][deriv];
        if(deriv)values[index][deriv]=values[index][deriv]+4*values[index-1][deriv-1];
    }
    std::vector<Series> result;
    for(const auto& row:rows){
        std::vector<Box> local(row.size());
        for(size_t index=0;index<row.size();++index)if(!zero(row[index]))for(size_t deriv=0;deriv<=index;++deriv)local[deriv]=local[deriv]+row[index]*values[index][deriv];
        std::vector<Box> coeff(order+1);
        for(int deriv=0;deriv<=order;++deriv){
            Box value;long binomial=1;
            for(int term=0;term<deriv;++term)binomial=binomial*(int(row.size())-1-term)/(term+1);
            for(int term=int(row.size())-1;term>=deriv;--term){value=binomial*local[term]+offset*value;if(term)binomial=binomial*(term-deriv)/term;}
            coeff[deriv]=value;
        }
        result.push_back(compose_series(argument,coeff));
    }
    return result;
}
inline std::array<Box,(tensor_degree+1)> derivative_controls(const std::vector<Box>& knot,int span,std::array<Box,(tensor_degree+1)> control,int deriv){
    for(int level=1;level<=deriv;++level) for(int slot=0;slot<=tensor_degree-level;++slot){
        int index=span+slot;
        control[slot]=((tensor_degree+1)-level)*(control[slot+1]-control[slot])/(knot[index+(tensor_degree+1)]-knot[index+level]);
    }
    return control;
}
inline Box spline_line(const std::vector<Box>& knot,int span,Box point,std::array<Box,(tensor_degree+1)> control,int deriv){
    for(int step=1;step<=tensor_degree-deriv;++step) for(int slot=tensor_degree-deriv;slot>=step;--slot){
        int index=span+slot+deriv;
        Box weight=Box::intersect((point-knot[index])/(knot[span+slot+(tensor_degree+1)-step]-knot[index]),Box::hull(0,1));
        Box low=control[slot-1],high=control[slot];
        Box hull(std::min(low.lo,high.lo),std::max(low.hi,high.hi));
        control[slot]=Box::intersect(hull,low+weight*(high-low));
    }
    return control[tensor_degree-deriv];
}
