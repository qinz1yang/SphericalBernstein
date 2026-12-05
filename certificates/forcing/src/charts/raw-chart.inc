struct Chart {Series plane,turn,height,normal_r,normal_l,normal_z,normal_t,cos_f,axial_scale;};
inline Chart graph_chart(Series s,Series v,Series a,Series shift,Series correction){
    Series axial=1-s,focal=1-v,pair=v*focal,cube=s*sq(s);
    Series trig=power(1+pair*sq(shift),-1),length=power(1+cube*v*sq(a),-1);
    Series nt=1+(3*(1-2*v)*shift+6*pair*dv(shift))*sq(trig);
    --order;tighten(nt,trig,length);
    Series nb=-(3*a+2*s*ds(a))*nt+6*s*focal*ds(shift)*a*sq(trig);
    Series nr=-s*a*nt+axial*nb,nz=-a*nt-nb;
    Series norm=power((1+cube*v*sq(a))*sq(nt)+sq(s)*(axial*v*sq(nb)+9*focal*sq(a)),-1);
    Series normal_r=(nr+3*focal*a*shift)*trig*norm;
    Series normal_l=(v*nr*shift-3*a)*trig*norm;
    nz=nz*norm;nt=nt*norm;
    capture(s,v,ellipse,length*trig,length*trig*shift,length*a,length,
        sq(s)*v*normal_r,sq(s)*normal_l,nt,cube*v*nz);
    Series angle_sq=cube*v*sq(correction),cos_f=trig_even(angle_sq,0),sin_f=correction*trig_even(angle_sq,1);
    Series base=cos_f*length,axial_scale=base+cube*v*sin_f*nz;
    tighten(base,axial_scale,normal_r,normal_l,nz,nt,cos_f,sin_f);
    if(axial_scale.val().lo<=0) throw Unresolved{};
    return {(base*trig+sq(s)*v*sin_f*normal_r)/axial_scale,
            (base*trig*shift+sq(s)*sin_f*normal_l)/axial_scale,
            (base*a+sin_f*nt)/axial_scale,normal_r,normal_l,nz,nt,cos_f,axial_scale};
}
