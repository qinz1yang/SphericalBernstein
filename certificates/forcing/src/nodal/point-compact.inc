Series compact(const Series& s,const Series& v,const Chart& graph,Series parameter){
#include "minors.inc"
    Series tangent=sq(middle)+pair*sq(left)+sq(s)*fo*sq(right);
    Series meridian=ax*(sq(ar)+pair*sq(br)+sq(s)*v*sq(er))+s;
    Series product=ar*left+br*middle+sq(s)*er*right;
    Series proj_b=a*ar+pair*b*br-1+sq(s)*v*e*er;
    Series proj_d=a*left+b*middle+sq(s)*e*right;
    Series c11=parameter*(len_sq*tangent-s*pair*sq(proj_d))+(1-parameter)*ax*tangent;
    Series c22=parameter*(len_sq*meridian-s*ax*sq(proj_b))+(1-parameter)*(sq(aa)+pair*sq(bb)+sq(s)*v*sq(ee));
    Series mixed=parameter*(len_sq*product-s*proj_b*proj_d)+(1-parameter)*(aa*left+bb*middle+sq(s)*ee*right);
    Series section=c11*sec_bb-2*ax*fo*mixed*sec_bd+c22*sec_dd;
    Series real=a*(sq(a)-3*pair*sq(b)),imag=b*(3*sq(a)-pair*sq(b));
    Series wall=real-v*imag, otherwall=real+fo*imag;
    Series wallprod=plane_sq*wall,det=other_minor_sq+parameter*axial_minor_sq;
    if(wall.val().lo<=0 || det.val().lo<=0) throw Unresolved{};
    Series orbit=wall*(a*ur+fo*b*ul)-otherwall*(a*ul-v*b*ur)+s*uz*wallprod;
    return (section*wallprod-3*det*orbit)*(power(norm_sq/len_sq,-1)/(det*wallprod));
}

