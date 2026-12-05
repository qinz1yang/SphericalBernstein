Box clear_squared;
Poly compact(const Poly& s,const Poly& v,const Chart& graph,Poly parameter){
#include "minors.inc"
    Poly tangent=sq(middle)+pair*sq(left)+sq(s)*fo*sq(right);
    Poly meridian=ax*(sq(ar)+pair*sq(br)+sq(s)*v*sq(er))+s;
    Poly product=ar*left+br*middle+sq(s)*er*right;
    Poly proj_b=a*ar+pair*b*br-1+sq(s)*v*e*er;
    Poly proj_d=a*left+b*middle+sq(s)*e*right;
    Poly c11=parameter*(len_sq*tangent-s*pair*sq(proj_d))+(1-parameter)*ax*tangent;
    Poly c22=parameter*(len_sq*meridian-s*ax*sq(proj_b))+(1-parameter)*(sq(aa)+pair*sq(bb)+sq(s)*v*sq(ee));
    Poly mixed=parameter*(len_sq*product-s*proj_b*proj_d)+(1-parameter)*(aa*left+bb*middle+sq(s)*ee*right);
    Poly section=c11*sec_bb-2*ax*fo*mixed*sec_bd+c22*sec_dd;
    Poly real=a*(sq(a)-3*pair*sq(b)),imag=b*(3*sq(a)-pair*sq(b));
    Poly wall=real-v*imag, otherwall=real+fo*imag;
    Poly wallprod=plane_sq*wall,det=other_minor_sq+parameter*axial_minor_sq;
    if(wall.val().lo<=0 || det.val().lo<=0) throw Unresolved{};
    if(std::getenv("FORCING_ENERGY")) measure_factor=norm_sq.val()*wall.val()/(root(det.val())*square(square(len_sq.val()))*root(len_sq.val()));
    Box length_sq=len_sq.val(), fourth=square(square(length_sq));
    clear_squared=norm_sq.val()*square(det.val()*wall.val())/(length_sq*fourth*square(fourth));
    Poly orbit=wall*(a*ur+fo*b*ul)-otherwall*(a*ul-v*b*ur)+s*uz*wallprod;
    return (section*wallprod-3*det*orbit)*(power(norm_sq/len_sq,-1)/(det*wallprod));
}

