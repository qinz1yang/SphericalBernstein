#pragma once
#include "cert_inputs.hpp"

#include "cert_formula.inc"
template<class Patch>
inline Bounds evaluate_fields(const Inputs& input,Box sigma,Box sbox,Box vbox,Patch patch){
    centered.coordinates(sbox,vbox);Series s=sbox,v=vbox;s.term[1][0]=v.term[0][1]=1;
    auto denom=[&](Box scale){return Series(scale)+(1-Series(scale))*s;};
    Series base_coord=s/denom(input.base.tau);base_coord.term[0][0]=Profiles::map_range(sbox,input.base.tau);
    const auto polys=poly_rows(base_coord,input.radial);
    Series gate=s/denom(input.base.gate),cube=gate*sq(gate),gate_power=cube;
    Series shift,seed,odd=1,gate_root=power(denom(input.base.gate),-1),seed_power=gate_root*sq(gate_root);
    std::vector<std::vector<Box>> identity;
    for(int index=0;index<=input.base.angular_degree;++index){std::vector<Box> basis(index+1);basis.back()=1;identity.push_back(basis);}
    auto angle=poly_rows(v,identity);
    for(int mode=0;mode<=input.base.angular_degree;++mode){
        shift=shift+gate_power*angle[mode]*polys[mode];gate_power=gate_power*cube;
        if(mode<12){if(mode) odd=2*angle[mode]-odd;seed=seed+seed_power*odd*polys[input.base.angular_degree+2+mode];seed_power=seed_power*cube;}
    }
    Series spline_coord=s/denom(input.tau);spline_coord.term[0][0]=sigma;
    Series spline_root=power(denom(input.gate),-1);
    Series correction=seed+spline_root*sq(spline_root)*patch(spline_coord,v);
    tighten(shift,correction);
    auto graph=graph_chart(s,v,polys[input.base.angular_degree+1],shift,correction);
    return curvature(s,v,graph);
}
inline Bounds evaluate(const Inputs& input,int row,int col,Box local_row,Box local_col,Box& sbox,Box& vbox,int jet_order=input_order){
    order=jet_order;
    auto interpolate=[](const std::vector<Box>& knots,int span,Box local){
        Box left=knots[span+tensor_degree],right=knots[span+(tensor_degree+1)];
        return Box::intersect(left+(right-left)*local,Box::hull(left,right));
    };
    Box sigma=interpolate(input.rows,row,local_row);
    sbox=Profiles::map_range(sigma,Box(1)/input.tau);vbox=interpolate(input.cols,col,local_col);
    return evaluate_fields(input,sigma,sbox,vbox,[&](const Series& radial,const Series& angular){return input.patch(row,col,radial,angular);});
}
