#pragma once
#include "axial.hpp"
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
struct Inputs {
    Model base{BASE_MODEL};
    std::vector<std::vector<Box>> radial=base.harmonic;
    std::vector<Box> spline,rows,cols;
    int nr,nc;
    Box tau,gate;
    // The released models have 256 radial and 192 angular spans; the collar below is defined for these.
    static constexpr int radial_spans=256,angular_spans=192;
    Inputs(){
        const char* path=std::getenv("SPLINE_PATH");
        if(!path) throw std::runtime_error("Set SPLINE_PATH");
        std::ifstream seed("data/refined.model"),fine(path);
        std::string tag;int degree,modes;
        if(!(seed>>tag>>degree>>modes)||tag!="NORMAL1"||degree!=34||modes!=12) throw std::runtime_error("Seed header");
        radial.push_back(base.height);
        for(int mode=0;mode<modes;++mode){std::vector<Box> row;for(int col=0;col<=degree;++col) row.push_back(read_dyadic(seed));radial.push_back(row);}
        if(!(fine>>tag>>nr>>nc>>degree)||(tag!="NORMAL_SPLINE2"&&tag!="NORMAL_SPLINE_Q")||degree!=tensor_degree||nr!=radial_spans||nc!=angular_spans) throw std::runtime_error("Spline header");
        tau=read_wide(fine);gate=read_wide(fine);
        // A stored dyadic is positive exactly when its upward endpoint is.
        if(tau.hi<=0||gate.hi<=0) throw std::runtime_error("Spline scales must be positive");
        if(tau.lo<=0||gate.lo<=0) throw NotEstablished("Spline scale below the working precision");
        rows=knots(nr);cols=knots(nc);
        for(int index=0;index<3+(nr+tensor_degree-3)*(nc+tensor_degree);++index) spline.push_back(read_wide(fine));
        if(seed>>tag || fine>>tag) throw std::runtime_error("Trailing data");
    }
    Series patch(int row,int col,const Series& radial_coord,const Series& angular_coord) const{
        const Box end=(Box(1)-cosine_knot(1,radial_spans))/Box(128),begin=end/Box(4);
        if(end.hi>=rows[tensor_degree+1].lo) throw Unresolved{};
        if(radial_coord.val().hi<=begin.lo) return patch_part(row,col,radial_coord,angular_coord,1);
        if(radial_coord.val().lo>=end.hi) return patch_part(row,col,radial_coord,angular_coord,0);
        Series weight=collar_bounds::cutoff((radial_coord-Series(begin))/Series(end-begin));
        return patch_part(row,col,radial_coord,angular_coord,1)+weight*patch_part(row,col,radial_coord,angular_coord,2);
    }
    Series patch_part(int row,int col,const Series& radial_coord,const Series& angular_coord,int part) const{
        Series radial_delta=radial_coord,angular_delta=angular_coord;
        radial_delta.term[0][0]=angular_delta.term[0][0]=0;
        Series out,radial_power=1;
        long row_fact=1;
        for(int dr=0;dr<=std::min(tensor_degree,order);++dr){
            if(dr) row_fact*=dr;
            std::array<std::array<Box,(tensor_degree+1)>,(tensor_degree+1)> net;
            for(int slot=0;slot<(tensor_degree+1);++slot){std::array<Box,(tensor_degree+1)> control;
                for(int rr=0;rr<(tensor_degree+1);++rr){int idx=row+rr;int first=idx<3?idx:3+(idx-3)*(nc+tensor_degree);
                    Box full=spline[idx<3?idx:first+col+slot],flat=idx<=tensor_degree?spline[first]:full;
                    control[rr]=part==0?full:(part==1?flat:full-flat);}
                auto radial_controls=derivative_controls(rows,row,control,dr);
                for(int rr=0;rr<=tensor_degree-dr;++rr)net[rr][slot]=radial_controls[rr];
            }
            Series angular_power=1;long col_fact=1;
            for(int dc=0;dc<=std::min(tensor_degree,order-dr);++dc){
                if(dc) col_fact*=dc;
                std::array<Box,(tensor_degree+1)> line;
                for(int rr=0;rr<=tensor_degree-dr;++rr)line[rr]=spline_line(cols,col,angular_coord.val(),derivative_controls(cols,col,net[rr],dc),dc);
                out=out+radial_power*angular_power*Series(spline_line(rows,row,radial_coord.val(),line,dr)/Box(row_fact*col_fact));
                angular_power=angular_power*angular_delta;
            }
            radial_power=radial_power*radial_delta;
        }
        return out;
    }
};
