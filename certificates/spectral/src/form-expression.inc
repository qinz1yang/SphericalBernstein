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
    auto trace = -(curvature+focal+pair_sum);
    auto potential = 4-2*(curvature*focal+(curvature+focal)*pair_sum+pair_product);
    auto tilt = 1+motion*sq(speed), volume = jacobian*tilt*power(tilt,-1);
    if(check_metric && (length_sq.val().lo<0x1p-8 || length_sq.val().hi>256 || volume.val().lo<0x1p-8 || volume.val().hi>256 || tilt.val().hi>256 || (motion*gap*sq(drift)).val().hi>256)) throw Unresolved{};
    auto axial_principal = volume/sq(tilt), linear = volume*trace*speed/tilt;
    auto angular = axial_principal*motion*gap*sq(drift)+volume/(tilt*length_sq), mixed = -axial_principal*factor*drift;
    auto angular_linear = motion*(-2*cosine*volume*speed*along(speed)/(tilt*length_sq)-linear*drift);
    linear=linear*factor;
    potential = potential*volume;
    tighten(axial_principal,angular,mixed,linear,angular_linear,potential);
    static const Series shift=[]() -> Box{
        const auto sign=std::getenv("INDUCED_SHIFT");
        if(sign && std::string(sign)=="minus") return -0x1p-8;
        if(sign && std::string(sign)=="plus") return 0x1p-8;
        throw std::runtime_error("Expected INDUCED_SHIFT minus or plus");
    }();
    const auto factor_shift=1+shift*tilt;
    axial_principal=axial_principal*factor_shift;
    angular=angular*factor_shift;
    mixed=mixed*factor_shift;
    potential=potential-shift*volume;
    return {target,axial_principal,angular,mixed,linear,angular_linear,potential};
}
