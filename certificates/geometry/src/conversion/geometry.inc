using Fields = std::array<Series, 12>;

inline Series in_wall(const Series& input, const Box& wall) {
    Series radial_step, wall_step;
    radial_step.term[1][0] = wall_step.term[0][1] = 1;
    const Series step = wall_step * (Series(-3 * (1-4*wall) * (3-4*wall))
        + wall_step * (Series(24-48*wall) - 16*wall_step));
    Series value;
    for (int radial = order; radial >= 0; --radial) {
        Series line;
        for (int angular = order-radial; angular >= 0; --angular)
            line = line * step + Series(input.term[radial][angular]);
        value = value * radial_step + line;
    }
    return value;
}

inline Fields form(const CenterChart& center, Box radial, Box wall, int degree) {
    order = degree;
    centered.coordinates(radial,wall);
    Series radius = radial, gap = wall;
    radius.term[1][0] = gap.term[0][1] = 1;
    auto axial = in_wall(center.axial_scale,wall);
    auto plane = in_wall(center.graph.plane,wall), turn = in_wall(center.graph.turn,wall);
    auto height = in_wall(center.graph.height,wall);
    tighten(axial, plane, turn, height);
    const auto cosine = (1-gap)*power(1-gap,-1), invariant = cosine*(1-4*gap);
    auto rotated = invariant*(3-4*gap)*turn, vertical = radius*invariant*height;
    const auto unit = power(sq(plane)+gap*sq(rotated)+sq(vertical),-1);
    auto first = (cosine*plane+gap*rotated)*unit, second = (-plane+cosine*rotated)*unit, third = vertical*unit;
    auto target = (1-radius)*sq(axial);
    tighten(first,second,third,target);
    --order;
    auto slope = ds(target);
    if (slope.val().hi >= 0) throw Unresolved{};
    auto radial_wall = -dv(target)/slope, radial_time = 2*(1-target)/slope;
    auto factor=target+Box(slab)*(1-target), motion=target*factor;
    tighten(radial_wall,radial_time);
    const auto along = [&](const Series& field) { return dv(field)+radial_wall*ds(field); };
    auto tangent_a = -2*cosine*along(first), tangent_b = -cosine*(second+2*gap*along(second));
    auto tangent_c = -2*cosine*along(third);
    auto time_a = radial_time*ds(first), time_b = radial_time*ds(second), time_c = radial_time*ds(third);
    tighten(tangent_a,tangent_b,tangent_c,time_a,time_b,time_c);
    auto length_sq = gap*(sq(tangent_a)+sq(tangent_c))+sq(tangent_b);
    tighten(length_sq);
    const auto inverse = power(length_sq,-1);
    auto normal_a = (gap*second*tangent_c-third*tangent_b)*inverse;
    auto normal_b = (third*tangent_a-first*tangent_c)*inverse;
    auto normal_c = (first*tangent_b-gap*second*tangent_a)*inverse;
    auto gaps = 3*sq(first)-gap*sq(second);
    tighten(normal_a,normal_b,normal_c,gaps);
    if (second.val().hi>=0 || gaps.val().lo<=0 || first.val().lo<=0) throw Unresolved{};
    auto jacobian = -length_sq*inverse*second*gaps/(3-4*gap);
    auto drift = (time_a*tangent_a+time_b*tangent_b+time_c*tangent_c)/length_sq;
    auto speed = time_a*normal_a+gap*time_b*normal_b+time_c*normal_c;
    tighten(jacobian,drift,speed);
    --order;
    auto curvature = -cosine*(normal_a*(tangent_a+2*gap*along(tangent_a))
        +2*gap*normal_b*along(tangent_b)+normal_c*(tangent_c+2*gap*along(tangent_c)))/length_sq;
    auto focal = -normal_b/second;
    auto pair_sum = -2*(3*normal_a*first-gap*normal_b*second)/gaps;
    auto pair_product = (3*sq(normal_a)-gap*sq(normal_b))/gaps;
    tighten(curvature,focal,pair_sum,pair_product);
    radial=intersect(radial,Box(0,1));
    const Box wallroot=root(wall), rr=root(radial), ar=root(1-radial);
    const auto area=sq(first)+gap*sq(second);
    const auto projection=(first*tangent_b-gap*second*tangent_a)/area;
    if((projection.val()+2*wallroot*tangent_c.val()).lo<=0.5 || area.val().lo<=0.0625 || length_sq.val().hi>=64)throw Unresolved{};
    const Box otherroot=root(Box(3));
    for(int sign:{-1,1}){
        const Box denom=otherroot*first.val()+sign*wallroot*second.val();
        if(denom.lo<=0)throw Unresolved{};
        const Box princ=(otherroot*normal_a.val()+sign*wallroot*normal_b.val())/denom;
        if(std::max(-princ.lo,princ.hi)>=8)throw Unresolved{};
    }
    for(auto princ:{focal.val(),curvature.val()})if(std::max(-princ.lo,princ.hi)>=8)throw Unresolved{};
    const Box mer=-2*wallroot*cosine.val()*inverse.val();
    auto scale=sq(axial)*(sq(plane)+gap*sq(rotated)+sq(vertical));
    auto comp=1+target*sq(speed), tilt=1+motion*sq(speed);
    tighten(scale,comp,tilt);
    const Box rho=rr*root(scale.val()), yy=ar*axial.val();
    const Box mm=root(square(yy)+Box(slab)*square(rho)), vm=yy*mm;
    const Box velocity=vm*speed.val();
    const Box sinheight(-0x1p-15,0x1p-15), cosheight(1-0x1p-30,1);
    const Box stretch=cosheight-sinheight*curvature.val();
    if(stretch.lo<=0)throw Unresolved{};
    const Box shear=vm*(wallroot*(drift/inverse).val()-sinheight*mer*along(speed).val()/stretch);
    const Box time=vm*radial_time.val();
    struct Jet { Box value, time, meridian, height; };
    auto field=[&](const Series& value){return Jet{value.val(),time*ds(value).val(),mer*along(value).val(),0};};
    auto product=[](Jet left,Jet right){return Jet{left.value*right.value,left.time*right.value+left.value*right.time,left.meridian*right.value+left.value*right.meridian,left.height*right.value+left.value*right.height};};
    auto sqrtjet=[](Jet arg){auto value=root(arg.value);return Jet{value,arg.time/(2*value),arg.meridian/(2*value),arg.height/(2*value)};};
    auto reciprocal=[](Jet arg){auto value=Box(1)/arg.value,der=-square(value);return Jet{value,der*arg.time,der*arg.meridian,der*arg.height};};
    auto normalstretch=[&](const Series& principal){auto jet=field(principal);return Jet{cosheight-sinheight*jet.value,-sinheight*jet.time,-sinheight*jet.meridian,-sinheight-cosheight*jet.value};};
    auto pairtrace=field(pair_sum),pairdet=field(pair_product);
    Jet pair{square(cosheight)-sinheight*cosheight*pairtrace.value+square(sinheight)*pairdet.value,
             -sinheight*cosheight*pairtrace.time+square(sinheight)*pairdet.time,
             -sinheight*cosheight*pairtrace.meridian+square(sinheight)*pairdet.meridian,
             2*cosheight*sinheight*(pairdet.value-1)-(square(cosheight)-square(sinheight))*pairtrace.value};
    auto jac=product(pair,product(normalstretch(curvature),normalstretch(focal)));
    if(jac.value.lo<=0 || pair.value.lo<=0 || normalstretch(focal).value.lo<=0)throw Unresolved{};
    auto multiplier=product(Jet{rho,-rho*vm,0,0},sqrtjet(field(comp)));
    auto relative=sq(speed)*radius*scale-1;
    tighten(relative);
    auto multiplier_sq=1+square(yy)*relative.val();
    multiplier_sq.lo=std::max(0.,multiplier_sq.lo);
    multiplier.value=intersect(multiplier.value,root(multiplier_sq));
    if(relative.val().hi<=0)multiplier.value.hi=std::min(1.,multiplier.value.hi);
    auto frozen=product(multiplier,reciprocal(product(jac,sqrtjet(field(tilt)))));
    auto norm=[&](Jet arg){return root(square(arg.time-shear*arg.meridian-velocity*arg.height)+square(arg.meridian/stretch)+square(arg.height));};
    const Box beta_time=-rr*scale.val()*axial.val()*mm/(-slope.val());
    const Box beta_mer=mer*rr*ar*(dv(sq(axial))-dv(scale)).val()/(-2*slope.val());
    const Box delta_mer=rr*inverse.val();
    const Box firstcol=beta_time-shear*beta_mer,secondcol=-shear*delta_mer;
    const Box diag1=square(firstcol)+square(secondcol),diag2=(square(beta_mer)+square(delta_mer))/square(stretch);
    const Box mixed=(firstcol*beta_mer+secondcol*delta_mer)/stretch;
    const Box op=root((diag1+diag2+root(square(diag1-diag2)+4*square(mixed)))/2);
    const auto shape_sq=sq(curvature)+sq(focal)+sq(pair_sum)-2*pair_product;
    const auto normal_speed_sq=motion*sq(speed);
    const auto normal_gradient_sq=motion*4*gap*(1-gap)*sq(along(speed))/length_sq;
    const auto mass=jacobian*tilt*power(tilt,-1);
    return {target,multiplier.value,norm(multiplier),op*multiplier.value,frozen.value,norm(frozen),op*frozen.value,
            shape_sq,normal_speed_sq,normal_gradient_sq,length_sq/mass,length_sq};
}
