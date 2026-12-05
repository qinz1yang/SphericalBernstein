using Fields = std::array<Series, 7>;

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
    const auto area=sq(first)+gap*sq(second);
    const Box wallroot=root(wall);
    const auto projection=(first*tangent_b-gap*second*tangent_a)/area;
    if((projection.val()+2*wallroot*tangent_c.val()).lo<=0.5 || area.val().lo<=0.0625 || length_sq.val().hi>=64)throw Unresolved{};
    const auto velocity_mer=-2*cosine*inverse*along(speed);
    const auto tangential=drift/inverse;
    const auto root_motion=root(intersect(motion.val(),Box(0,2)));
    const auto motion_rate=(1-target)*(factor+target*(1-Box(slab)));
    const auto acceleration=motion_rate*speed+motion*radial_time*ds(speed);
    struct Jet { Box value,time,mer,height; };
    auto field=[&](const Series& value){return Jet{value.val(),root_motion*(radial_time*ds(value)).val(),(-2*cosine*inverse*along(value)).val()*wallroot,0};};
    auto add=[](Jet left,Jet right){return Jet{left.value+right.value,left.time+right.time,left.mer+right.mer,left.height+right.height};};
    auto neg=[](Jet arg){return Jet{-arg.value,-arg.time,-arg.mer,-arg.height};};
    auto mul=[](Jet left,Jet right){return Jet{left.value*right.value,left.time*right.value+left.value*right.time,left.mer*right.value+left.value*right.mer,left.height*right.value+left.value*right.height};};
    auto inv=[](Jet arg){Box unit=Box(1)/arg.value,factor=-square(unit);return Jet{unit,factor*arg.time,factor*arg.mer,factor*arg.height};};
    const Jet one{1},sine{Box(-0x1p-15,0x1p-15),0,0,Box(1-0x1p-31,1)},cos{Box(1-0x1p-31,1),0,0,Box(-0x1p-15,0x1p-15)};
    const Jet sinc{Box(1-0x1p-31,1),0,0,Box(-0x1p-15,0x1p-15)},wall_factor{wallroot,0,(-cosine*inverse).val(),0};
    auto signed_field=[&](const Series& value){return mul(wall_factor,field(value));};
    const Jet scaling{root_motion,motion_rate.val(),0,0};
    auto moving_signed=[&](const Series& value){return mul(scaling,signed_field(value));};
    const auto velocity=mul(scaling,field(speed)),prime=moving_signed(velocity_mer),theta=mul(sine,inv(cos)),tilt=add(one,mul(velocity,velocity));
    if(witness_mode && !(third.val().lo>0x1p-7 || third.val().hi < -0x1p-7))throw Unresolved{};
    if(witness_mode) witness_height=third.val();
    const auto sqrt_three=Jet{root(Box(3))};
    auto other=[&](bool plus){auto sign=[&](Jet value){return plus?value:neg(value);};
        return neg(mul(add(mul(sqrt_three,field(normal_a)),sign(signed_field(normal_b))),inv(add(mul(sqrt_three,field(first)),sign(signed_field(second))))));};
    const std::array<Jet,4> shape{field(curvature),field(focal),other(true),other(false)};
    std::array<Jet,4> stretch,bend;
    Jet coefficient{};
    Box maxstretch;
    for(int index=0;index<4;++index){
        auto principal=shape[index];
        if(std::max(-principal.value.lo,principal.value.hi)>=8)throw Unresolved{};
        stretch[index]=add(cos,neg(mul(sine,principal)));
        maxstretch.hi=std::max(maxstretch.hi,stretch[index].value.hi);
        bend[index]=mul(add(sine,mul(cos,principal)),inv(stretch[index]));
        auto numerator=add(one,mul(principal,principal));
        if(!index)numerator=add(numerator,mul(mul(prime,prime),inv(tilt)));
        coefficient=add(coefficient,mul(numerator,inv(add(one,neg(mul(principal,theta))))));
    }
    coefficient=mul(coefficient,mul(sinc,inv(cos)));
    auto transverse=mul(prime,inv(stretch[0])),shift=add(moving_signed(tangential),neg(mul(sine,transverse)));
    auto gradient=[&](Jet value){return std::array<Box,3>{value.time-shift.value*value.mer-velocity.value*value.height,value.mer/stretch[0].value,value.height};};
    auto axial_entry=add(neg(field(acceleration)),mul(shift,prime)),mixed=neg(transverse);
    Box hess=square(axial_entry.value)+2*square(mixed.value)+square(bend[0].value),thirdnorm,coefgrad;
    auto accumulate=[&](Jet value,int multiplicity){for(auto component:gradient(value))thirdnorm=thirdnorm+multiplicity*square(component);};
    accumulate(axial_entry,1);accumulate(mixed,2);accumulate(bend[0],1);
    thirdnorm=thirdnorm+2*(square(transverse.value)+square(bend[0].value))*(square(mixed.value)+square(bend[0].value));
    double difference=0;
    for(int index=1;index<4;++index){
        hess.hi=std::max(hess.hi,square(bend[index].value).hi);
        auto deriv=gradient(bend[index]);
        for(int dir=0;dir<3;++dir)thirdnorm=thirdnorm+square(deriv[dir])+2*square(deriv[dir]+(dir==2?Box(-1,1):Box(0)));
        for(int other_index=1;other_index<index;++other_index){auto diff=bend[index].value-bend[other_index].value;difference=std::max({difference,-diff.lo,diff.hi});}
    }
    thirdnorm=thirdnorm+6*square(Box(difference)/(root(area.val())*cos.value-0x1p-15));
    for(auto component:gradient(coefficient))coefgrad=coefgrad+square(component);
    const auto differential=root(1+square(velocity.value)+square(shift.value*stretch[0].value)+square(maxstretch));
    return {target,root(1+square(velocity.value)),root(hess),root(thirdnorm),coefficient.value,root(coefgrad),differential};
}
