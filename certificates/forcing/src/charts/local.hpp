#pragma once
#include <map>
#include <memory>
#include "binary.hpp"
#include "interval-elementary.hpp"

namespace fast_geometry {
using Box=Binary;
inline bool zero(Box value) { return value.lo==0 && value.hi==0; }
#include "binary-series.inc"

inline Series trig_even(const Series& argument, int offset) {
    if (argument.val().lo < -1 || argument.val().hi > 1) throw Unresolved{};
    static const auto coefficients=[] {
        std::array<std::array<std::array<Box,19>,input_order+1>,2> table{};
        for(int kind=0;kind<=1;++kind) for(int derivative=0;derivative<=input_order;++derivative) {
            mpz_class factorial=1, choose=1;
            for(int index=0;index<=18;++index) {
                if(index>0) factorial*=(2*index+kind-1)*(2*index+kind);
                if(index<derivative) continue;
                if(index>derivative) choose=choose*index/(index-derivative);
                table[kind][derivative][index]=Binary(::Box::rational(mpq_class(index%2?-choose:choose,factorial)));
            }
        }
        return table;
    }();
    std::vector<Box> expansion(order+1);
    for(int derivative=0;derivative<=order;++derivative) {
        Box value(-0x1p-96,0x1p-96);
        for(int index=18;index>=derivative;--index)
            value=coefficients[offset][derivative][index]+value*argument.val();
        expansion[derivative]=value;
    }
    return compose_series(argument,expansion);
}

#include "envelope.hpp"
#include "raw-chart.inc"
inline ::Box slab, reference_d;
struct CenterChart { Chart graph; Series axial_scale; };

using Line=std::array<Box,input_order+1>;
inline Line row_line(const ::Series& source,int degree,bool angular) {
    Line result{};
    for(int index=0;index<=degree;++index)
        result[index]=Box(angular?source.term[0][index]:source.term[index][0]);
    return result;
}

struct RadialPiece {
    Box coordinate;
    Line height;
    std::vector<Line> modes,seed;
};
struct AngularPiece { Box coordinate; std::vector<Line> modes; };
using Key=std::pair<mpz_class,mpz_class>;

#include "full-field.hpp"

class Source {
    const energy_interval::Data& data;
    const int degree;
    std::map<Key,RadialPiece> radial_cache;
    std::map<Key,AngularPiece> angle_cache;

    std::unique_ptr<FullField> family;
    std::vector<std::vector<::Box>> seed_rows;

    const RadialPiece& radial(::Box interval) {
        Key key{interval.lo,interval.hi};
        if(const auto cached=radial_cache.find(key);cached!=radial_cache.end()) return cached->second;
        ::order=degree;
        ::Series radius=interval;
        radius.term[1][0]=1;
        const auto denominator=[&](::Box tau) { return ::Series(tau)+(1-::Series(tau))*radius; };
        auto base=radius/denominator(data.base.tau);
        base.term[0][0]=Profiles::map_range(interval,data.base.tau);
        auto twist=radius/denominator(data.base.gate);
        twist.term[0][0]=Profiles::map_range(interval,data.base.gate);
        const auto polynomials=poly_rows(base,data.polynomials);
        const auto cube=twist*::sq(twist);
        auto mode_power=cube;
        RadialPiece result{Box(interval),row_line(polynomials.back(),degree,false),{}, {}};
        for(int mode=0;mode<=data.base.angular_degree;++mode) {
            result.modes.push_back(row_line(mode_power*polynomials[mode],degree,false));
            mode_power=mode_power*cube;
        }
        const auto seed=poly_rows(base,seed_rows);
        const auto scaling=::power(denominator(data.base.gate),-1);
        auto seed_power=scaling*::sq(scaling);
        for(const auto& poly:seed) {
            result.seed.push_back(row_line(seed_power*poly,degree,false));
            seed_power=seed_power*cube;
        }
        return radial_cache.emplace(std::move(key),std::move(result)).first->second;
    }

    const AngularPiece& angle(::Box interval) {
        Key key{interval.lo,interval.hi};
        if(const auto cached=angle_cache.find(key);cached!=angle_cache.end()) return cached->second;
        ::order=degree;
        ::Series angular=interval;
        angular.term[0][1]=1;
        AngularPiece result{Box(interval),{}};
        for(const auto& mode:poly_rows(angular,data.angle_polynomials)) result.modes.push_back(row_line(mode,degree,true));
        return angle_cache.emplace(std::move(key),std::move(result)).first->second;
    }

public:
    CenterChart chart(::Box radial_box,::Box wall) {
        order=degree;
        const auto& radial_piece=radial(radial_box);
        const auto invariant=energy_interval::angle_value(wall);
        const auto& angle_piece=angle(invariant);
        Series radius=radial_piece.coordinate, angular=angle_piece.coordinate, height, shift;
        radius.term[1][0]=angular.term[0][1]=1;
        centered.coordinates(radius.val(),angular.val());
        for(int dr=0;dr<=degree;++dr) {
            height.term[dr][0]=radial_piece.height[dr];
            for(int dc=0;dr+dc<=degree;++dc) for(int mode=0;mode<=data.base.angular_degree;++mode)
                shift.term[dr][dc]=shift.term[dr][dc]+radial_piece.modes[mode][dr]*angle_piece.modes[mode][dc];
        }
        Series correction;
        Line odd{};
        odd[0]=1;
        for(int mode=0;mode<12;++mode) {
            if(mode) for(int dc=0;dc<=degree;++dc) odd[dc]=2*angle_piece.modes[mode][dc]-odd[dc];
            for(int dr=0;dr<=degree;++dr) for(int dc=0;dr+dc<=degree;++dc)
                correction.term[dr][dc]=correction.term[dr][dc]+radial_piece.seed[mode][dr]*odd[dc];
        }
        auto seed=major(correction);
        correction=correction+family->field(radial_box,invariant);
        ellipse=ellipse+seed;
        tighten(height,shift,correction);
        auto graph=graph_chart(radius,angular,height,shift,correction);
        tighten(graph.plane,graph.turn,graph.height,graph.axial_scale);
        return {graph,graph.axial_scale};
    }
public:
    Source(const energy_interval::Data& model,int derivatives):data(model),degree(derivatives) {
        if(degree<3 || degree>input_order || degree>tensor_degree) throw std::runtime_error("Geometry derivative order");
        std::ifstream seed("inputs/seed.model");
        std::string tag;
        int seed_degree,modes;
        if(!(seed>>tag>>seed_degree>>modes) || tag!="NORMAL1" || seed_degree!=34 || modes!=12) throw std::runtime_error("Ray seed");
        seed_rows.resize(modes);
        for(auto& row:seed_rows) for(int index=0;index<=seed_degree;++index) row.push_back(read_dyadic(seed));
        if(seed>>tag) throw std::runtime_error("Trailing ray seed");
        family=FullField::family(degree);
    }
};
}
