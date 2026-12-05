#pragma once
#include "axial.hpp"
#include "change.hpp"

template<class T> struct Delta {T mass_ratio,potential,bb,bd,dd,cov_bb,cov_bd,cov_dd;};
using GraphDelta=Delta<Binary>;
template<class T> Jet2<T> dr(const Jet2<T>& value) {return {value.rs,value.rr,value.ra};}
template<class T> Jet2<T> da(const Jet2<T>& value) {return {value.av,value.ra,value.aa};}

template<class T> Delta<T> graph_delta(Jet2<T> s,Jet2<T> v,Jet2<T> a,Jet2<T> as,Jet2<T> g,Jet2<T> gs,Jet2<T> gv,Jet2<T> height) {
    using Field=Jet2<T>;
    using Varied=Jet2<Change<T>>;
    Field axial=1-s,focal=1-v,pair=v*focal,cube=s*square(s);
    Field trig=1/root(1+pair*square(g)),length=root(1+cube*v*square(a));
    Field nt=1+(3*(1-2*v)*g+6*pair*gv)*square(trig);
    Field nb=-(3*a+2*s*as)*nt+6*s*focal*gs*a*square(trig);
    Field nr=-s*a*nt+axial*nb,nz=-a*nt-nb;
    Field norm=root(square(length)*square(nt)+square(s)*(axial*v*square(nb)+9*focal*square(a)));
    Field normal_r=(nr+3*focal*a*g)*trig/norm,normal_l=(v*nr*g-3*a)*trig/norm;
    Field angle_sq=cube*v*square(height);
    Field multiplier=length*height*circular(angle_sq,1)/circular(angle_sq,0);
    Field adjustment=cube*v*multiplier*nz/norm,denominator=1+adjustment;
    Varied plane=vary(trig,(square(s)*v*multiplier*normal_r-trig*adjustment)/denominator);
    Varied turn=vary(trig*g,(square(s)*multiplier*normal_l-trig*g*adjustment)/denominator);
    Varied high=vary(a,(multiplier*nt/norm-a*adjustment)/denominator);
    Varied ss=vary(s,Field(0)),vv=vary(v,Field(0)),ax=1-ss,fo=1-vv,pa=vv*fo,parity=1-2*vv;
    Varied ar=plane+2*ss*dr(plane),br=turn+2*ss*dr(turn),er=3*high+2*ss*dr(high);
    Varied left=6*da(plane)-turn,middle=plane+3*parity*turn+6*pa*da(turn),right=3*high+6*vv*da(high);
    Varied first=ss*plane+ax*ar,second=ss*turn+ax*br,third=ss*high+ax*er;
    Varied ur=second*fo*right-third*middle,ul=-first*right+vv*third*left;
    Varied uz=-plane*(fo*br*right-er*middle)+fo*turn*(ar*right-vv*er*left)-high*(ar*middle-pa*br*left);
    Varied ut=first*middle-pa*second*left;
    Change<T> rad=s.value,ang=v.value,zz=ax.value,cc=fo.value,pr=pa.value;
    Change<T> radius=square(plane.value)+pr*square(turn.value);
    radius.base=1;
    Change<T> length_sq=rad*radius+zz+rad*square(rad)*ang*square(high.value);
    Change<T> normal_sq=square(rad)*(ang*square(ur.value)+cc*square(ul.value)+zz*rad*ang*square(uz.value))+square(ut.value);
    Change<T> proj_b=plane.value*ar.value+pr*turn.value*br.value-1+square(rad)*ang*high.value*er.value;
    Change<T> proj_d=plane.value*left.value+turn.value*middle.value+square(rad)*high.value*right.value;
    Change<T> hbb=zz*(square(ar.value)+pr*square(br.value)+square(rad)*ang*square(er.value))+rad-rad*zz*square(proj_b)/length_sq;
    Change<T> hdd=pr*square(left.value)+square(middle.value)+square(rad)*cc*square(right.value)-rad*pr*square(proj_d)/length_sq;
    Change<T> hbd=ar.value*left.value+br.value*middle.value+square(rad)*er.value*right.value-rad*proj_b*proj_d/length_sq;
    Change<T> det=normal_sq/length_sq;
    Change<T> sec_bb=rad*(ur.value*(-ar.value+2*zz*ar.rs)+cc*ul.value*(-br.value+2*zz*br.rs)-zz*uz.value)+ut.value*((2*zz-rad)*er.value+2*rad*zz*er.rs);
    Change<T> sec_bd=ang*ur.value*(6*ar.av-br.value)+ul.value*(ar.value+3*parity.value*br.value+6*pr*br.av)+ut.value*(3*er.value+6*ang*er.av);
    Change<T> sec_dd=ur.value*(3*parity.value*left.value+6*pr*left.av-middle.value)+cc*ul.value*(left.value+6*middle.av)+ut.value*(-3*right.value+6*cc*right.av);
    Change<T> trace=(hdd*sec_bb-2*zz*cc*hbd*sec_bd+hbb*sec_dd)/det;
    Change<T> section=rad*(ang*square(trace)-2*(ang*sec_bb*sec_dd-zz*cc*square(sec_bd))/det)/det;
    Change<T> real=plane.value*(square(plane.value)-3*pr*square(turn.value)),imag=turn.value*(3*square(plane.value)-pr*square(turn.value));
    Change<T> wall=real-ang*imag,sin_wall=real+cc*imag;
    Change<T> radial_normal=plane.value*ur.value+cc*turn.value*ul.value;
    Change<T> angular_normal=plane.value*ul.value-ang*turn.value*ur.value;
    Change<T> roots=rad*(3*ang*square(radial_normal)-6*ang*radial_normal*angular_normal*sin_wall/wall
        +square(angular_normal)*(9*radius*square(radius)/square(wall)-3*cc))/(det*square(radius));
    Change<T> potential=(AXIAL+4)+section+roots+(AXIAL-1)*rad*square(rad)*ang*square(uz.value)/det;
#if AXIAL == 4
    Change<T> mass=wall*root(normal_sq)/(square(square(length_sq))*root(length_sq));
#else
    Change<T> mass=wall*root(normal_sq)/(square(square(length_sq))*length_sq*root(length_sq));
#endif
    Change<T> scale=mass*length_sq/det,inv=1/(mass*length_sq);
    return {mass.delta/mass.base,potential.delta,(scale*hdd).delta,(-scale*hbd).delta,(scale*hbb).delta,(inv*hbb).delta,(inv*hbd).delta,(inv*hdd).delta};
}
