struct Dual {
    Series value, variation;
    Dual(long scalar=0):value(scalar){}
    Dual(Series base,Series tangent=0):value(base),variation(tangent){}
};
Centering wall_center;
void shrink(Dual& field,int degree){
    int saved=order;order=degree;
    wall_center.tighten(field.value);wall_center.tighten(field.variation);order=saved;
}
Dual operator+(const Dual& left,const Dual& right){return {left.value+right.value,left.variation+right.variation};}
Dual operator-(const Dual& left,const Dual& right){return {left.value-right.value,left.variation-right.variation};}
Dual operator*(const Dual& left,const Dual& right){return {left.value*right.value,left.variation*right.value+left.value*right.variation};}
Dual inverse(const Dual& field){Series inv=power(field.value,-2);return {inv,-field.variation*sq(inv)};}
Dual operator/(const Dual& left,const Dual& right){return left*inverse(right);}
Dual norminv(const Dual& field){Series inv=power(field.value,-1);return {inv,-field.variation*inv*sq(inv)*Series(Box(1)/2)};}
Dual dx(const Dual& field){return {ds(field.value),ds(field.variation)};}
Dual dw(const Dual& field){return {dv(field.value),dv(field.variation)};}
Dual squarejet(const Dual& field){return {sq(field.value),2*field.value*field.variation};}
Series convert(const Series& field,Box wall){
    Series res;
    for(int rad=0;rad<=order;++rad){
        for(int angle=0;angle<=order-rad;++angle){
            Box coeff=1;
            for(int single=0;single<=angle;++single){
                int idx=2*angle-single;
                if(rad+idx<=order) res.term[rad][idx]=res.term[rad][idx]+Box(binomials[angle][single])*coeff*field.term[rad][angle];
                coeff=coeff*(2*wall);
            }
        }
    }
    return res;
}
using Vector=std::array<Dual,3>;
struct Slice {Dual nr,nl,nt,area,trace,bbar,tbar;};
struct Domain {
    Dual wall,focal,shift,radial;
    Dual angular(const Dual& field) const {return dw(field)+shift*dx(field);}
    Slice slice(const Vector& point,bool curvature) const {
        const auto& [front,side,top]=point;
        int degree=curvature?1:2;
        Dual first=3*angular(front)-side;
        Dual middle=front-3*wall*side+3*focal*angular(side);
        Dual last=3*angular(top);
        shrink(first,degree);shrink(middle,degree);shrink(last,degree);
        Dual speed2=focal*squarejet(first)+squarejet(middle)+focal*squarejet(last);
        shrink(speed2,degree);
        if(!curvature && speed2.value.val().hi>Box(256).lo)throw Unresolved{};
        const Dual speedinv=norminv(speed2);
        Dual nr=(focal*side*last-top*middle)*speedinv;
        Dual nl=(top*first-front*last)*speedinv;
        Dual nt=(front*middle-focal*side*first)*speedinv;
        shrink(nr,degree);shrink(nl,degree);shrink(nt,degree);
        Dual orbit=front*(squarejet(front)-3*focal*squarejet(side))-wall*side*(3*squarejet(front)-focal*squarejet(side));
        shrink(orbit,degree);
        if(orbit.value.val().lo<=0) throw Unresolved{};
        const Dual area=orbit/speedinv;
        if(!curvature) return {nr,nl,nt,area,0,0,0};
        const Dual orbit_der=3*(squarejet(front)-focal*squarejet(side)-2*wall*side*front)*nr
            -3*(2*focal*front*side+wall*(squarejet(front)-focal*squarejet(side)))*nl;
        const Dual trace=(nr*(-3*wall*first+3*focal*angular(first)-middle)
            +focal*nl*(first+3*angular(middle))+nt*(-3*wall*last+3*focal*angular(last)))/speed2-orbit_der/orbit;
        Dual bbar=radial*(dx(front)*nr+focal*dx(side)*nl+dx(top)*nt);
        Dual tbar=3*focal*radial*(dx(front)*first+dx(side)*middle+dx(top)*last)/speed2;
        shrink(bbar,degree);shrink(tbar,degree);
        return {nr,nl,nt,area,trace,bbar,tbar};
    }
};
struct Bounds {Box mass,margin,robin;bool active;};
Bounds evaluate(Source& source, ::Box radial, ::Box angular, bool axial, Box parameter, Box cut_ax, Box cut_bind){
    auto graph=source.chart(radial,angular).graph;
    Series x=Box(radial),v=Box(angular);
    x.term[1][0]=v.term[0][1]=1;
    Series a=1-x, pair=v*(1-v), size=sq(graph.plane)+pair*sq(graph.turn)+sq(x)*v*sq(graph.height);
    tighten(size);
    const Box wall=root(intersect(v.val(),Box(0,1)));
    if(size.val().lo<=0)throw Unresolved{};
    Series rad=size+x*a*ds(size);
    --order;tighten(rad);++order;
    if(rad.val().lo<=0)throw Unresolved{};
    Series inv=power(size,-1),front=graph.plane*inv,side=graph.turn*inv,top=x*graph.height*inv;
    tighten(front,side,top);
    Series walljet=wall;walljet.term[0][1]=1;
    wall_center.coordinates(x.val(),wall);
    const Dual ww=walljet,fo=convert(1-v,wall);
    const Dual shift=ww*Dual(convert(-2*x*a*dv(size)/rad,wall));
    const Domain domain{ww,fo,shift,convert(-2*x*size/rad,wall)};
    Vector point{convert(front,wall),ww*Dual(convert(side,wall)),ww*Dual(convert(top,wall))};

    const Dual compact=convert(x*size,wall),ax=convert(a,wall);
    const Dual band=ax*(ax+Dual(Series(parameter))*compact);
    const Box range=(ax-Dual(Series(axial?cut_ax:cut_bind))*compact).value.val();
    if(std::getenv("BARRIER_CORE")){
        const auto center=domain.slice(point,false);
        const double multiplier=(ax-64*compact).value.val().hi>=0 ? 8 : 128;
        return {center.area.value.val(),Box(multiplier)*center.area.value.val(),0,true};
    }
    if((axial && range.lo>0)||(!axial && range.hi<0))return {0,range,0,false};
    const auto center=domain.slice(point,false);
    const Dual phi=axial ? 1-4*ax/compact : 1+5*ww-squarejet(ww);
    const Box tol=Box(1)/Box(1L<<20);
    const Dual angle=Dual(Series(Box(-tol.hi,tol.hi)),1)*phi;
    const Series cs=trig_even(sq(angle.value),0),sn=angle.value*trig_even(sq(angle.value),1);
    const Dual cosine{cs,-sn*angle.variation},sine{sn,cs*angle.variation};
    const Vector normal{center.nr,center.nl,center.nt};
    Vector moved,axis;
    for(int idx=0;idx<3;++idx){moved[idx]=point[idx]*cosine+normal[idx]*sine;axis[idx]=normal[idx]*cosine-point[idx]*sine;shrink(moved[idx],2);}
    order=2;
    const auto cur=domain.slice(moved,true);
    const Dual projection=axis[0]*cur.nr+fo*axis[1]*cur.nl+axis[2]*cur.nt;
    const Dual accel=domain.radial*(band*dx(cur.bbar)+Dual(Series(Box(1)/2))*dx(band)*cur.bbar)
        -cur.tbar*(band*domain.angular(cur.bbar)+Dual(Series(Box(1)/2))*domain.angular(band)*cur.bbar);
    const Dual qinv=norminv(1+band*squarejet(cur.bbar));
    const Dual factor=cur.area/center.area*projection*qinv;
    const Dual residual=factor*(cur.trace+accel*squarejet(qinv)+(3*compact-5*ax)*cur.bbar);
    Box robin=0;
    if(range.lo<=0 && range.hi>=0){
        if(phi.value.val().lo<=0)throw Unresolved{};
        robin=root(band.value.val())*(factor*cur.bbar).variation.val()/phi.value.val();
        if(!axial)robin=-robin;
    }
    
    return {center.area.value.val(),-residual.variation.val(),robin,true};
}
