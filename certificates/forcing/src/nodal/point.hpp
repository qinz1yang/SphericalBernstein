#pragma once
namespace point {
#include "chart.inc"
#include "point-compact.inc"

using Jet4=std::array<Box,5>;
Jet4 extract(const Series& value,int axis){
    Jet4 result;
    for(int deriv=0;deriv<=4;++deriv) result[deriv]=axis?value.term[0][deriv]:value.term[deriv][0];
    return result;
}
struct Radial {
    std::vector<Jet4> shift,seed,fit;
    Series height;
    Radial(const disk::Span& span, Box sb){
        order=4;
        Series rad=sb;rad.term[1][0]=1;
        auto denom=[&](Box scale){return Series(scale)+Series(1-scale)*rad;};
        auto& source=span.source;
        auto rows=poly_rows(rad/denom(source.base.tau),source.radial);
        height=rows[source.base.angular_degree+1];
        Series gate=rad/denom(source.base.gate),cube=gate*sq(gate),gpow=cube;
        Series inv=power(denom(source.base.gate),-1),spow=inv*sq(inv);
        for(int mode=0;mode<=source.base.angular_degree;++mode){
            shift.push_back(extract(gpow*rows[mode],0));gpow=gpow*cube;
            if(mode<12){seed.push_back(extract(spow*rows[source.base.angular_degree+2+mode],0));spow=spow*cube;}
        }
        inv=power(denom(source.tau),-1);
        Series scale=inv*sq(inv),offset=rad/denom(source.tau)-Series(span.origin);
        for(const auto& row:span.radial){
            Series value=row.back();
            for(int index=12;index>=0;--index) value=value*offset+Series(row[index]);
            fit.push_back(extract(scale*value,0));
        }
    }
};
struct Angular {
    std::vector<Jet4> shift,seed,fit;
    Angular(const disk::Span& span,Box vb){
        order=4;
        Series angle=vb;angle.term[0][1]=1;
        Series argument=2*angle-1,last=1,mode=1,odd=1;
        for(int band=0;band<=span.source.base.angular_degree;++band){
            shift.push_back(extract(mode,1));
            if(band<12){if(band) odd=2*mode-odd;seed.push_back(extract(odd,1));}
            Series next=band?2*argument*mode-last:argument;last=mode;mode=next;
        }
        Series even=1,legendre=1;
        for(int band=0;band<int(span.radial.size());++band){
            fit.push_back(extract(legendre,1));
            int ell=2*band+1;
            even=Series(Box(2*ell+1)/Box(ell+1))*angle*legendre-Series(Box(ell)/Box(ell+1))*even;
            legendre=Series(Box(2*ell+3)/Box(ell+2))*even-Series(Box(ell+1)/Box(ell+2))*legendre;
        }
    }
};
Series contract(const std::vector<Jet4>& rows,const std::vector<Jet4>& cols){
    Series total;
    for(size_t band=0;band<rows.size();++band) for(int row=0;row<=4;++row) for(int col=0;col<=4-row;++col)
        total.term[row][col]=total.term[row][col]+rows[band][row]*cols[band][col];
    return total;
}
std::array<Box,3> values(const Radial& row,const Angular& col,Box sb,Box vb,Box parameter){
    order=4;
    Series rad=sb,angle=vb;rad.term[1][0]=1;angle.term[0][1]=1;
    auto chart=graph_chart(rad,angle,row.height,contract(row.shift,col.shift),contract(row.seed,col.seed)+contract(row.fit,col.fit));
    auto factor=compact(rad,angle,chart,Series(parameter));
    return {factor.val(),factor.val()+2*sb*factor.term[1][0],3*(factor.val()+2*vb*factor.term[0][1])};
}
}
