#pragma once
#include "graph.hpp"
#include "fourth.hpp"
#include <map>

inline Interval cosine_knot(int index,int count) {
    if(!index) return 1;
    if(2*index>count) return -cosine_knot(count-index,count);
    if(2*index==count) return 0;
    if(count==3 && index==1) return Interval(1)/2;
    if(count%2) throw std::logic_error("knot denominator");
    return root((1+cosine_knot(index,count/2))/2);
}
inline std::vector<Binary> knot_vector(int count) {
    std::vector<Binary> out(TENSOR_DEGREE,0);
    for(int index=0;index<=count;++index) out.emplace_back((1-cosine_knot(index,count))/2);
    out.insert(out.end(),TENSOR_DEGREE,Binary(1));return out;
}
struct ControlNet {
    int rows=0,cols=0;
    std::vector<Binary> values;
    Binary& at(int row,int col) {return values[row*cols+col];}
    Binary at(int row,int col) const {return values[row*cols+col];}
    ControlNet()=default;
    ControlNet(int radial,int angular):rows(radial),cols(angular),values(radial*angular) {}
};
#include "collar_bounds.hpp"
#include <cstdlib>

inline Interval wide_control(std::istream& input) {
    mpz_class mantissa;
    int exponent;
    if (!(input >> mantissa >> exponent) || abs(mantissa) >= (mpz_class(1)<<113) ||
        exponent < -16606 || exponent > 16383) throw std::runtime_error("Invalid dyadic");
    int shift = exponent + int(Interval::bits);
    if (shift >= 0) return {mantissa << shift, mantissa << shift};
    return {mantissa >> -shift, -((-mantissa) >> -shift)};
}

struct Spline {
    static constexpr int degree = TENSOR_DEGREE;
    using Line = std::array<Binary, degree+1>;
    using Nets = std::array<std::array<ControlNet,4>,4>;
    Binary tau, gate;
    std::vector<Binary> radial, angular;
    Nets full, flat, difference;
    Interval begin, end;

    void derivatives(Nets& nets) {
        for (int ds=0;ds<=3;++ds) for (int dv=0;ds+dv<=3;++dv) if (ds || dv) {
            auto& previous = dv ? nets[ds][dv-1] : nets[ds-1][0];
            auto& current = nets[ds][dv];
            current = ControlNet(previous.rows-(dv==0),previous.cols-(dv!=0));
            for (int row=0;row<current.rows;++row) for (int col=0;col<current.cols;++col) {
                Binary step = dv ? angular[col+degree+1]-angular[col+dv] : radial[row+degree+1]-radial[row+ds];
                auto next = dv ? previous.at(row,col+1) : previous.at(row+1,col);
                current.at(row,col) = (degree+1-(dv ? dv : ds))*(next-previous.at(row,col))/step;
            }
        }
    }

    Spline() {
        const char* path=std::getenv("SPLINE_PATH");
        if (!path) throw std::runtime_error("Missing model");
        std::ifstream input(path);
        std::string tag;
        int rows,cols,declared;
        if (!(input>>tag>>rows>>cols>>declared) || (tag!="NORMAL_SPLINE2" && tag!="NORMAL_SPLINE_Q") ||
            rows!=256 || cols!=192 || declared!=degree) throw std::runtime_error("Spline header");
        const Interval tau_input=wide_control(input),gate_input=wide_control(input);
        // A stored dyadic is positive exactly when its upward endpoint is.
        if(tau_input.hi<=0||gate_input.hi<=0) throw std::runtime_error("Spline scales must be positive");
        if(tau_input.lo<=0||gate_input.lo<=0) throw NotEstablished("Spline scale below the working precision");
        tau=Binary(tau_input); gate=Binary(gate_input);
        radial=knot_vector(rows); angular=knot_vector(cols);
        end=(1-cosine_knot(1,rows))/128; begin=end/4;
        full[0][0]=ControlNet(rows+degree,cols+degree);
        flat[0][0]=difference[0][0]=ControlNet(degree+1,cols+degree);
        for (int row=0;row<rows+degree;++row) {
            Interval first=wide_control(input);
            for (int col=0;col<cols+degree;++col) {
                Interval value=(row<3 || !col) ? first : wide_control(input);
                full[0][0].at(row,col)=Binary(value);
                if (row<=degree) {
                    flat[0][0].at(row,col)=Binary(first);
                    difference[0][0].at(row,col)=Binary(value-first);
                }
            }
        }
        if (input>>tag) throw std::runtime_error("Trailing spline data");
        derivatives(full);
        derivatives(flat); derivatives(difference);
    }

    static std::pair<int,int> spans(const std::vector<Binary>& knots,Binary point) {
        int first=0,last=int(knots.size())-2*degree-2;
        while (first<last && knots[first+degree+1].hi<point.lo) ++first;
        while (last>first && knots[last+degree].lo>point.hi) --last;
        return {first,last};
    }

    struct Basis {
        std::array<Line,4> weights{};
        Basis(const std::vector<Binary>& knots,int span,Binary point) {
            point=intersect(point,{knots[span+degree].lo,knots[span+degree+1].hi});
            Line previous{}; previous[degree]=1;
            for (int level=0;level<=degree;++level) {
                if (degree-level<=3) for (int slot=0;slot<=level;++slot)
                    weights[degree-level][slot]=previous[degree-level+slot];
                if (level==degree) break;
                Line next{};
                for (int slot=degree-level;slot<=degree;++slot) {
                    int index=span+slot;
                    auto fraction=intersect((point-knots[index])/(knots[index+level+1]-knots[index]),{0,1});
                    next[slot]=next[slot]+fraction*previous[slot];
                    next[slot-1]=next[slot-1]+(1-fraction)*previous[slot];
                }
                previous=next;
            }
        }
        Binary sum(const Line& controls,int deriv) const {
            Binary value=controls[0],hull=value;
            for (int slot=1;slot<=degree-deriv;++slot) {
                value=value+weights[deriv][slot]*(controls[slot]-controls[0]);
                hull={std::min(hull.lo,controls[slot].lo),std::max(hull.hi,controls[slot].hi)};
            }
            return intersect(value,hull);
        }
    };

    using JetGrid=std::array<std::array<Binary,4>,4>;
    static JetGrid piece(const Nets& nets,int row,int col,const Basis& rb,const Basis& cb,int limit) {
        JetGrid result{};
        for (int ds=0;ds<=limit;++ds) for (int dv=0;dv+ds<=limit;++dv) {
            Line lines{};
            for (int offset=0;offset<=degree-ds;++offset) {
                Line controls{};
                for (int slot=0;slot<=degree-dv;++slot) controls[slot]=nets[ds][dv].at(row+offset,col+slot);
                lines[offset]=cb.sum(controls,dv);
            }
            result[ds][dv]=rb.sum(lines,ds);
        }
        return result;
    }

    AxisJet cutoff(Binary range) const {
        auto exact=[](double value){return Interval::rational(mpq_class(value));};
        Series argument(Interval::hull(exact(range.lo),exact(range.hi)));
        argument.term[1][0]=1;
        ::order=3;
        auto weight=collar_bounds::cutoff((argument-Series(begin))/Series(end-begin));
        return {Binary(weight.val()),Binary(weight.term[1][0]),Binary(2*weight.term[2][0]),Binary(6*weight.term[3][0])};
    }

    Field evaluate(Field s,Field v,std::array<Binary,4>* third=nullptr) const {
        Field coord=s/(Field(tau)+(1-Field(tau))*s);
        auto [row_start,row_end]=spans(radial,coord.value);
        auto [col_start,col_end]=spans(angular,v.value);
        int order=third ? 3 : 2;
        JetGrid jet;
        for (auto& line:jet) line.fill({INFINITY,-INFINITY});
        for (int col=col_start;col<=col_end;++col) {
            Basis cb(angular,col,v.value);
            auto merge=[&](const JetGrid& local) {
                for (int ds=0;ds<=order;++ds) for (int dv=0;ds+dv<=order;++dv) {
                    auto& result=jet[ds][dv]; auto value=local[ds][dv];
                    result={std::min(result.lo,value.lo),std::max(result.hi,value.hi)};
                }
            };
            for (int row=row_start;row<=row_end;++row) {
                auto range=intersect(coord.value,{radial[row+degree].lo,radial[row+degree+1].hi});
                if (row || range.lo>=Binary(end).hi) {
                    merge(piece(full,row,col,Basis(radial,row,range),cb,order)); continue;
                }
                if (range.hi>=Binary(end).lo)
                    merge(piece(full,row,col,Basis(radial,row,{std::max(range.lo,Binary(end).lo),range.hi}),cb,order));
                range.hi=std::min(range.hi,Binary(end).hi);
                Basis rb(radial,row,range);
                auto inside=piece(flat,row,col,rb,cb,order);
                if (range.hi>Binary(begin).lo) {
                    auto weight=cutoff(range);
                    auto delta=piece(difference,row,col,rb,cb,order);
                    for (int ds=0;ds<=order;++ds) for (int dv=0;ds+dv<=order;++dv)
                        for (int term=0;term<=ds;++term)
                            inside[ds][dv]=inside[ds][dv]+choose4[ds][term]*weight[term]*delta[ds-term][dv];
                }
                merge(inside);
            }
        }

        auto scale=Field(gate)+(1-Field(gate))*s;
        if(third) {
            const auto coordinate=stretch_jet(coord.value,tau,s.value),binding=binding_jet(gate,s.value);
            for(int ds=0;ds<=3;++ds) {
                AxisJet outer{};
                for(int index=0;index<=ds;++index) outer[index]=jet[index][3-ds];
                (*third)[ds]=jet_product(composed(outer,coordinate),binding)[ds];
            }
        }
        return Field(jet[0][0],jet[1][0]*coord.rs,jet[0][1],jet[2][0]*square(coord.rs)+jet[1][0]*coord.rr,jet[1][1]*coord.rs,jet[0][2])/(scale*root(scale));
    }
};
inline Model seed_model(const Model& base) {
    Model seed=base;
    std::ifstream input("data/refined.model");std::string tag;int degree,modes;
    if(!(input>>tag>>degree>>modes) || tag!="NORMAL1" || degree!=34 || modes!=12) throw std::runtime_error("seed header");
    seed.radial_degree=degree;seed.angular_degree=modes-1;seed.harmonic.assign(modes,std::vector<Interval>(degree+1));
    for(auto& row:seed.harmonic) for(auto& entry:row) entry=read_dyadic(input);
    if(input>>tag) throw std::runtime_error("seed trailing data");
    return seed;
}
inline Field from_jet(const Jet& jet) {return {Binary(jet[0]),Binary(jet[1]),0,Binary(jet[2]),0,0};}
inline Field angular_field(const Jet& jet) {return {Binary(jet[0]),0,Binary(jet[1]),0,0,Binary(jet[2])};}
struct GraphRadial {
    Radial base;
    std::vector<Field> seed;
    Binary height_fourth;
    std::vector<Binary> gate_fourth,seed_third;
};
struct ExtendedAngular:Angular {std::vector<Binary> fourth_value;};
struct Correction {
    Model model{BASE_MODEL},seed=seed_model(model);
    Profiles profiles{model},seed_profiles{seed};
    Spline spline;
    GraphRadial radial(const Cell& cell) const {
        GraphRadial data{profiles.radial(cell,3),{},{},{},{}};
        auto coordinate=Profiles::map_jet(data.base.s,model.tau,cell.box);
        auto basis=seed_profiles.radial_basis.center(cell.middle);
        Field s(Binary(data.base.s),1),den=Field(Binary(model.gate))+(1-Field(Binary(model.gate)))*s;
        Field binding=s/den,cube=binding*square(binding),gate=1/(den*root(den));
        auto stretch=stretch_jet(Binary(cell.box),Binary(model.tau),s.value);
        auto binding_high=stretch_jet(binding.value,Binary(model.gate),s.value);
        auto cube_high=jet_product(binding_high,jet_product(binding_high,binding_high));
        auto seed_gate=binding_jet(Binary(model.gate),s.value);
        for(int index=0;index<=seed.angular_degree;++index) {
            auto center=Profiles::combine(seed.harmonic[index],basis);
            auto row=Chebyshev::enclose(center,seed_profiles.radial_bounds[index+1],cell.box-cell.middle,2);
            data.seed.push_back(gate*from_jet(compose(row,coordinate)));
            const auto high=composed(polynomial_jet(center,seed_profiles.radial_bounds[index+1],cell),stretch);
            data.seed_third.push_back(jet_product(high,seed_gate)[3]);
            seed_gate=jet_product(seed_gate,cube_high);
            gate=gate*cube;
        }
        const auto poly=[&](const std::vector<Interval>& coefficients,size_t index) {
            return composed(polynomial_jet(Profiles::combine(coefficients,basis),profiles.radial_bounds[index],cell),stretch);
        };
        data.height_fourth=poly(model.height,0)[4];
        auto base_gate=cube_high;
        for(int index=0;index<=model.angular_degree;++index) {
            data.gate_fourth.push_back(jet_product(poly(model.harmonic[index],index+1),base_gate)[4]);
            base_gate=jet_product(base_gate,cube_high);
        }
        return data;
    }
    using Inputs=std::array<Field,8>;
    using Thirds=std::array<std::array<Binary,4>,8>;
    ExtendedAngular angle(const Cell& cell) const {
        ExtendedAngular result{profiles.angular(cell),{}};
        const auto center=profiles.angular_basis.center(cell.middle);
        for(int index=0;index<=model.angular_degree;++index)
            result.fourth_value.push_back(fourth(center[index],profiles.angular_basis.endpoint[index],cell));
        return result;
    }
    Inputs inputs(const GraphRadial& radial,const Angular& angular,Thirds* high=nullptr,const std::vector<Binary>* angular_fourth=nullptr) const {
        const auto& base=radial.base;
        Field s(Binary(base.s),1),v(Binary(angular.cell.box),0,1);
        s.value.hi=std::min(1.,s.value.hi);v.value.hi=std::min(1.,v.value.hi);
        Field odd=1,normal;
        for(size_t mode=0;mode<radial.seed.size();++mode) {
            if(mode) odd=2*angular_field(angular.basis[mode])-odd;
            normal=normal+radial.seed[mode]*odd;
        }
        normal=normal+spline.evaluate(s,v,high ? &(*high)[7] : nullptr);
        Binary jet[5][5];
        int order=high ? 4 : 3;
        for(int ds=0;ds<=order;++ds) for(int dv=0;ds+dv<=order;++dv)
            for(size_t term=0;term<angular.basis.size();++term)
                jet[ds][dv]=jet[ds][dv]+(ds==4 ? radial.gate_fourth[term] : Binary(base.gates[term][ds]))
                    *(dv==4 ? angular_fourth->at(term) : Binary(angular.basis[term][dv]));
        if(high) {
            (*high)[2][3]=Binary(base.height[3]);
            (*high)[3][3]=radial.height_fourth;
            std::array<Binary,4> angular_odd{1};
            for(size_t term=0;term<radial.seed.size();++term) {
                const auto& seed=radial.seed[term];
                std::array<Binary,4> seed_deriv={seed.value,seed.rs,seed.rr,radial.seed_third[term]};
                for(int ds=0;ds<=3;++ds) {
                    int dv=3-ds;
                    if(term) angular_odd[dv]=2*Binary(angular.basis[term][dv])-angular_odd[dv];
                    (*high)[7][ds]=(*high)[7][ds]+seed_deriv[ds]*angular_odd[dv];
                }
            }
            for(int ds=0;ds<=3;++ds) {
                (*high)[4][ds]=jet[ds][3-ds];
                (*high)[5][ds]=jet[ds+1][3-ds];
                (*high)[6][ds]=jet[ds][4-ds];
            }
        }
        auto angle=[&](int ds,int dv){return Field(jet[ds][dv],jet[ds+1][dv],jet[ds][dv+1],jet[ds+2][dv],jet[ds+1][dv+1],jet[ds][dv+2]);};
        Field as(Binary(base.height[1]),Binary(base.height[2]),0,Binary(base.height[3]));
        return {s,v,from_jet(base.height),as,angle(0,0),angle(1,0),angle(0,1),normal};
    }
    GraphDelta evaluate(const GraphRadial& radial,const Angular& angular) const {
        const auto data=inputs(radial,angular);
        return std::apply([](auto... fields){return graph_delta(fields...);},data);
    }
};
