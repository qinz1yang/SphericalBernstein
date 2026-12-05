struct Chart {Series plane,turn,height,normal_r,normal_l,normal_z,normal_t,cos_f;};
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
    Series angle_sq=cube*v*sq(correction),cos_f=trig_even(angle_sq,0),sin_f=correction*trig_even(angle_sq,1);
    Series base=cos_f*length,axial_scale=base+cube*v*sin_f*nz;
    tighten(base,axial_scale,normal_r,normal_l,nz,nt,cos_f,sin_f);
    if(axial_scale.val().lo<=0) throw Unresolved{};
    return {(base*trig+sq(s)*v*sin_f*normal_r)/axial_scale,
            (base*trig*shift+sq(s)*sin_f*normal_l)/axial_scale,
            (base*a+sin_f*nt)/axial_scale,normal_r,normal_l,nz,nt,cos_f};
}
struct Bounds {Box factor,ds,dv,gradient,margin,stretch,radial,jacobian,metric,axial,induced_gradient,speed_gradient,measure;};
inline Bounds curvature(Series s,Series v,const Chart& graph,const Box* domain=nullptr){
    Series a=graph.plane,b=graph.turn,e=graph.height,ax=1-s,fo=1-v,pair=v*fo,parity=1-2*v;
    tighten(a,b,e);--order;
    Series ar=a+2*s*ds(a),br=b+2*s*ds(b),er=3*e+2*s*ds(e);
    Series left=6*dv(a)-b,middle=a+3*parity*b+6*pair*dv(b),right=3*e+6*v*dv(e);
    tighten(ar,br,er,left,middle,right);
    Series aa=s*a+ax*ar,bb=s*b+ax*br,ee=s*e+ax*er;
    Series ur=bb*fo*right-ee*middle,ul=-aa*right+v*ee*left;
    Series uz=-a*(fo*br*right-er*middle)+fo*b*(ar*right-v*er*left)-e*(ar*middle-pair*br*left);
    Series ut=aa*middle-pair*bb*left;
    tighten(ur,ul,uz,ut);
    Series norm_sq=sq(s)*(v*sq(ur)+fo*sq(ul)+ax*s*v*sq(uz))+sq(ut);
    Series plane_sq=sq(a)+pair*sq(b),horizontal=s*plane_sq+ax;
    Series len_sq=horizontal+s*sq(s)*v*sq(e);
    tighten(norm_sq,plane_sq,horizontal,len_sq);
    Series proj_b=a*ar+pair*b*br-1+sq(s)*v*e*er, proj_d=a*left+b*middle+sq(s)*e*right;
    Series hbb=ax*(sq(ar)+pair*sq(br)+sq(s)*v*sq(er))+s-s*ax*sq(proj_b)/len_sq;
    Series hdd=pair*sq(left)+sq(middle)+sq(s)*fo*sq(right)-s*pair*sq(proj_d)/len_sq;
    Series hbd=ar*left+br*middle+sq(s)*er*right-s*proj_b*proj_d/len_sq;
    Series det=norm_sq/len_sq;
    tighten(hbb,hdd,hbd,det);--order;
    Series sec_bb=s*(ur*(-ar+2*ax*ds(ar))+fo*ul*(-br+2*ax*ds(br))-ax*uz)+ut*((2*ax-s)*er+2*s*ax*ds(er));
    Series sec_bd=v*ur*(6*dv(ar)-br)+ul*(ar+3*parity*br+6*pair*dv(br))+ut*(3*er+6*v*dv(er));
    Series sec_dd=ur*(3*parity*left+6*pair*dv(left)-middle)+fo*ul*(left+6*dv(middle))+ut*(-3*right+6*fo*dv(right));
    tighten(sec_bb,sec_bd,sec_dd);
    Series section=(hdd*sec_bb-2*ax*fo*hbd*sec_bd+hbb*sec_dd)/det;
    Series real=a*(sq(a)-3*pair*sq(b)),imag=b*(3*sq(a)-pair*sq(b));
    Series cos_wall=real-v*imag,sin_wall=real+fo*imag;
    tighten(section,cos_wall,sin_wall);
    Series orbit=-3*(a*ur+fo*b*ul-(sin_wall/cos_wall)*(a*ul-v*b*ur))/plane_sq-(AXIAL-1)*s*uz;
    Series scale=power(norm_sq/len_sq,-1),factor=scale*(section+orbit);
    Series speed=(sq(s)*(v*ur*graph.normal_r+fo*ul*graph.normal_l+s*ax*v*uz*graph.normal_z)+ut*graph.normal_t)*power(norm_sq,-1)/graph.cos_f;
    Series radial=s*plane_sq/horizontal,phase=e*horizontal*power(plane_sq,-1)/plane_sq;
    tighten(factor,speed,radial,phase);
    Box jac=ds(radial).val()*(phase+2*v*dv(phase)).val()-2*v.val()*dv(radial).val()*ds(phase).val();
    Box beta_factor=(factor+2*s*ds(factor)).val();
    Box angle_factor=(factor+2*v*dv(factor)).val();
    Box sb=domain?domain[0]:s.val(),vb=domain?domain[1]:v.val();
    Box beta_square=(1-sb)*vb*square(beta_factor);
    Box angle_square=9*(1-vb)*square(angle_factor);
    Box grad=root(beta_square+angle_square);
    Box cross=6*ax.val()*pair.val()*hbd.val()*beta_factor*angle_factor;
    Box induced_square=(len_sq.val()/det.val())*(hdd.val()*beta_square-cross+hbb.val()*angle_square);
    if(induced_square.hi<0)throw std::logic_error("Negative squared gradient enclosure");
    Box induced_gradient=root(Box(std::max(mpz_class(0),induced_square.lo),induced_square.hi));
    Box bound(a.val().abs_upper()+3*b.val().abs_upper(),a.val().abs_upper()+3*b.val().abs_upper());
    Box axial_ratio=Box(1)/root(len_sq.val());
    Box metric=(det/(len_sq*(hbb+hdd))).val(),speed_gradient;
    if(domain){
        if(metric.lo<=0)throw Unresolved{};
        auto angular=dv(speed);
        Box quotient=sb.lo>0?square(angular.val())/sb:sb*square(ds(angular).val());
        speed_gradient=root((4*sb*(1-sb)*square(ds(speed).val())+36*vb*(1-vb)*quotient)/metric);
    }
    Box factor_range=factor.val();
#ifdef MOMENT_DISK
    if(domain)factor_range=requested_range(factor,factor_range,domain[2]);
#endif
    const Box length_square=len_sq.val();
#if AXIAL == 4
    const Box measure=cos_wall.val()*root(norm_sq.val())/(square(square(length_square))*root(length_square));
#else
    const Box measure=cos_wall.val()*root(norm_sq.val())/(square(square(length_square))*length_square*root(length_square));
#endif
    return {factor_range,ds(factor).val(),dv(factor).val(),grad,axial_ratio*cos_wall.val()/square(bound),speed.val(),ds(radial).val(),jac,metric,axial_ratio,induced_gradient,speed_gradient,measure};
}
