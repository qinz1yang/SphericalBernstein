#pragma once
#include <map>
#include <memory>
#include "decimal.hpp"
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

#include "binary-chart.inc"
inline ::Box slab, reference_d;
inline ::Box left_q=energy_interval::ratio(11,50);
inline int robin_exponent=4;
inline bool check_metric=false;
#include "profile-jets.hpp"
struct CenterChart { Chart graph; Series axial_scale; };
#include "form-expression.inc"

using Line=std::array<Box,input_order+1>;
inline Line row_line(const ::Series& source,int degree,bool angular) {
    Line result{};
    for(int index=0;index<=degree;++index)
        result[index]=Box(angular?source.term[0][index]:source.term[index][0]);
    return result;
}

using Weights=std::array<Box,tensor_degree+1>;
struct Active { int span; std::array<Weights,input_order+1> weights; };
inline std::vector<Active> basis(const std::vector<::Box>& knots,int cells,::Box limits,int degree) {
    std::vector<Active> result;
    for(int start=0;start<cells;++start) {
        const auto region=energy_interval::hull(knots[start+tensor_degree],knots[start+tensor_degree+1]);
        if(limits.hi<region.lo || limits.lo>region.hi) continue;
        const auto clip=::Box::intersect(region,limits);
        Active entry{start,{}};
        for(int derivative=0;derivative<=degree;++derivative) for(int index=0;index<=tensor_degree-derivative;++index) {
            std::array<::Box,tensor_degree+1> control{};
            control[index]=1;
            entry.weights[derivative][index]=Box(spline_line(knots,start,clip,control,derivative));
        }
        result.push_back(entry);
    }
    if(result.empty()) throw std::runtime_error("Spline span missing");
    return result;
}

struct RadialPiece {
    Box coordinate;
    Line height, stretch, gate;
    std::vector<Line> modes;
    std::vector<Active> spans;
    std::vector<Line> seed;
};
struct AngularPiece { Box coordinate; std::vector<Line> modes; std::vector<Active> spans; };
using Net=std::array<Weights,tensor_degree+1>;
struct Tensor { Net net; Box bounds, center; };
using SpanPolys=std::array<std::array<Tensor,input_order+1>,input_order+1>;
using Key=std::pair<mpz_class,mpz_class>;
#include "ray-net.inc"
#include "full-field.hpp"

class Source {
    const energy_interval::Data& data;
    const int degree;
    std::vector<SpanPolys> tensors;
    std::map<Key,RadialPiece> radial_cache;
    std::map<Key,AngularPiece> angle_cache;
    std::unique_ptr<RaySpline> inherited,ray;
    std::unique_ptr<ProfileJets> spectral;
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
        auto stretch=radius/denominator(data.tau);
        stretch.term[0][0]=Profiles::map_range(interval,data.tau);
        const auto inv_root=::power(denominator(data.gate),-1);
        RadialPiece result{Box(interval),row_line(polynomials.back(),degree,false),row_line(stretch,degree,false),
            row_line(inv_root*::sq(inv_root),degree,false),{},basis(data.row_knots,data.rows,stretch.val(),degree)};
        for(int mode=0;mode<=data.base.angular_degree;++mode) {
            result.modes.push_back(row_line(mode_power*polynomials[mode],degree,false));
            mode_power=mode_power*cube;
        }
        if(ray || spectral || family) {
            const auto seed=poly_rows(base,seed_rows);
            const auto scaling=::power(denominator(data.base.gate),-1);
            auto seed_power=scaling*::sq(scaling);
            for(const auto& poly:seed) {
                result.seed.push_back(row_line(seed_power*poly,degree,false));
                seed_power=seed_power*cube;
            }
        }
        return radial_cache.emplace(std::move(key),std::move(result)).first->second;
    }

    const AngularPiece& angle(::Box interval) {
        Key key{interval.lo,interval.hi};
        if(const auto cached=angle_cache.find(key);cached!=angle_cache.end()) return cached->second;
        ::order=degree;
        ::Series angular=interval;
        angular.term[0][1]=1;
        AngularPiece result{Box(interval),{},basis(data.col_knots,data.columns,interval,degree)};
        for(const auto& mode:poly_rows(angular,data.angle_polynomials)) result.modes.push_back(row_line(mode,degree,true));
        return angle_cache.emplace(std::move(key),std::move(result)).first->second;
    }

    Series spline(const RadialPiece& row,const AngularPiece& col) const {
        Series coefficient;
        bool found=false;
        for(const auto& rr:row.spans) for(const auto& cc:col.spans) {
            const auto& tensor=tensors[rr.span*data.columns+cc.span];
            for(int dr=0;dr<=degree;++dr) for(int dc=0;dr+dc<=degree;++dc) {
                const auto& block=tensor[dr][dc];
                Box sum=block.center;
                for(int first=0;first<=tensor_degree-dr;++first) {
                    Box line;
                    for(int second=0;second<=tensor_degree-dc;++second)
                        line=line+cc.weights[dc][second]*block.net[first][second];
                    sum=sum+rr.weights[dr][first]*line;
                }
                const Box value=intersect(sum,block.bounds);
                auto& previous=coefficient.term[dr][dc];
                previous=found?Box(std::min(previous.lo,value.lo),std::max(previous.hi,value.hi)):value;
            }
            found=true;
        }
        Series delta,gate;
        for(int index=0;index<=degree;++index) {
            gate.term[index][0]=row.gate[index];
            if(index) delta.term[index][0]=row.stretch[index];
        }
        Series result;
        for(int dr=degree;dr>=0;--dr) {
            Series line;
            for(int dc=0;dr+dc<=degree;++dc) line.term[0][dc]=coefficient.term[dr][dc];
            result=result*delta+line;
        }
        return result*gate;
    }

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
        if(ray || spectral || family) {
            Line odd{};
            odd[0]=1;
            for(int mode=0;mode<12;++mode) {
                if(mode) for(int dc=0;dc<=degree;++dc) odd[dc]=2*angle_piece.modes[mode][dc]-odd[dc];
                for(int dr=0;dr<=degree;++dr) for(int dc=0;dr+dc<=degree;++dc)
                    correction.term[dr][dc]=correction.term[dr][dc]+radial_piece.seed[mode][dr]*odd[dc];
            }
            if(spectral) correction=correction+spectral->value(radial_box,invariant,degree);
            else if(family) correction=correction+family->field(radial_box,invariant);
            else {
                const auto added=ray->value(radial_box,invariant);
                correction=correction+inherited->value(radial_box,invariant)+added*angle_quotient(radius*sq(radius)*angular*sq(added));
            }
        } else correction=spline(radial_piece,angle_piece);
        tighten(height,shift,correction);
        auto graph=graph_chart(radius,angular,height,shift,correction);
        tighten(graph.plane,graph.turn,graph.height,graph.axial_scale);
        return {graph,graph.axial_scale};
    }
public:
    Source(const energy_interval::Data& model,int derivatives,bool corrected=false,const char* jets=nullptr):data(model),degree(derivatives),tensors(data.rows*data.columns) {
        if(degree<3 || degree>input_order || degree>tensor_degree) throw std::runtime_error("Geometry derivative order");
        if(corrected || jets) {
            const std::string p2="inputs/";
            std::ifstream seed(p2+"refined.model");
            std::string tag;
            int seed_degree,modes;
            if(!(seed>>tag>>seed_degree>>modes) || tag!="NORMAL1" || seed_degree!=34 || modes!=12) throw std::runtime_error("Ray seed");
            seed_rows.resize(modes);
            for(auto& row:seed_rows) for(int index=0;index<=seed_degree;++index) row.push_back(read_dyadic(seed));
            if(seed>>tag) throw std::runtime_error("Trailing ray seed");
            if(jets) {
                if(std::string(jets)=="nodal") family=FullField::family(degree,"inputs/results/root-parameter30/centers.family");
                else spectral=std::make_unique<ProfileJets>(jets);
                return;
            }
            inherited=std::make_unique<RaySpline>(p2+"packed-423.model",degree,true);
            ray=std::make_unique<RaySpline>("inputs/ray-0.model",degree,false);
            return;
        }
        const std::array<int,6> factorial{1,1,2,6,24,120};
        for(int row=0;row<data.rows;++row) for(int col=0;col<data.columns;++col) {
            for(int dr=0;dr<=degree;++dr) {
                std::array<std::array<::Box,tensor_degree+1>,tensor_degree+1> radial_net{};
                for(int angular=0;angular<=tensor_degree;++angular) {
                    std::array<::Box,tensor_degree+1> line;
                    for(int index=0;index<=tensor_degree;++index) {
                        const int offset=row+index;
                        line[index]=data.controls[offset<3?offset:3+(offset-3)*(data.columns+tensor_degree)+col+angular];
                    }
                    const auto derivative=derivative_controls(data.row_knots,row,line,dr);
                    for(int index=0;index<=tensor_degree-dr;++index) radial_net[index][angular]=derivative[index];
                }
                for(int dc=0;dr+dc<=degree;++dc) {
                    auto& block=tensors[row*data.columns+col][dr][dc];
                    block.bounds={INFINITY,-INFINITY};
                    for(int first=0;first<=tensor_degree-dr;++first) {
                        const auto derivative=derivative_controls(data.col_knots,col,radial_net[first],dc);
                        for(int second=0;second<=tensor_degree-dc;++second) {
                            const Box val(derivative[second]/::Box(factorial[dr]*factorial[dc]));
                            if(!first && !second) block.center=Box(val.lo);
                            block.net[first][second]=val-block.center;
                            block.bounds.lo=std::min(block.bounds.lo,val.lo);
                            block.bounds.hi=std::max(block.bounds.hi,val.hi);
                        }
                    }
                }
            }
        }
    }

    std::pair<Fields,Fields> enclose(::Box radial_box,::Box wall,::Box center_r,::Box center_w) {
        try {
            centered.record();
            const auto point=chart(center_r,center_w);
            centered.enclose();
            const auto region=chart(radial_box,wall);
            centered.record();
            auto first=form(point,Box(center_r),Box(center_w),degree-1);
            centered.enclose();
            auto second=form(region,Box(radial_box),Box(wall),degree-1);
            centered.mode=0;
            return {first,second};
        } catch(...) { centered.mode=0; throw; }
    }
};
}
