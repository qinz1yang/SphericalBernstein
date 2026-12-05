#pragma once
#include "fast-geometry.hpp"

namespace fast_geometry {
inline Box united(Box first,Box second) { return {std::min(first.lo,second.lo),std::max(first.hi,second.hi)}; }
inline bool separated(Box first,Box second) { return first.lo>second.hi || second.lo>first.hi; }
inline double magnitude(Box value) { return std::max(-value.lo,value.hi); }
inline double width(Box value) { return (Box(value.hi)-value.lo).hi; }
inline Box binary_domain(const ::Box& value) {
    const auto endpoint=[](const mpz_class& integer) {
        const double candidate=std::ldexp(integer.get_d(),-static_cast<int>(::Box::bits));
        const auto converted=energy_interval::from_double(candidate);
        if(converted.lo!=integer || converted.hi!=integer) throw std::runtime_error("Inexact atlas boundary");
        return candidate;
    };
    return {endpoint(value.lo),endpoint(value.hi)};
}

struct Taylor {
    Box range, center, radial, wall, rr, rw, ww, full_radial, full_wall;
    Taylor()=default;
    Taylor(const Series& point,const Series& domain): range(domain.val()), center(point.val()),
        radial(point.term[1][0]),wall(point.term[0][1]),rr(domain.term[2][0]),rw(domain.term[1][1]),ww(domain.term[0][2]),
        full_radial(domain.term[1][0]),full_wall(domain.term[0][1]) {}
    Box evaluate(Box dr,Box dw) const {
        const auto linear=center+dr*radial+dw*wall;
        return intersect(intersect(range,linear+square(dr)*rr+dr*dw*rw+square(dw)*ww),center+dr*full_radial+dw*full_wall);
    }
    Box derivative(Box dr,Box dw) const { return intersect(full_radial,radial+2*dr*rr+dw*rw); }
    double error(double dr,double dw) const {
        return (square(Box(dr))*width(rr)+Box(dr)*dw*width(rw)+square(Box(dw))*width(ww)).hi;
    }
};
struct Patch {
    Box radial,wall,center_r,center_w;
    std::array<Taylor,7> polynomials;
};
struct Branch { Box wall,target; int low=-1,high=-1,patch=-1; };
using Values=std::array<Box,6>;

class Atlas {
    Source& source;
    std::vector<Branch> branches;
    std::vector<Patch> patches;
    int root_index=-1;
    double tolerance;
    bool corrected;

    int add(::Box radial,::Box wall,int radial_level,int wall_level) {
        const int index=int(branches.size());
        branches.push_back({binary_domain(wall),{}});
        const auto cr=energy_interval::midpoint(radial),cw=energy_interval::midpoint(wall);
        if(radial_level>=5 && wall_level>=4) {
            try {
                const auto [point,domain]=source.enclose(radial,wall,cr,cw);
                Patch patch{binary_domain(radial),binary_domain(wall),binary_domain(cr),binary_domain(cw),{}};
                for(int field=0;field<7;++field) patch.polynomials[field]=Taylor(point[field],domain[field]);
                const auto dr=patch.radial-patch.center_r,dw=patch.wall-patch.center_w;
                const auto& target=patch.polynomials[0];
                const auto a=point[1].val(),b=point[2].val();
                if(a.lo<=0 || b.lo<=0) throw Unresolved{};
                const double principal=std::sqrt(a.lo*b.lo), gap_scale=std::sqrt(patch.wall.hi);
                const double reference[7]={0,a.lo,b.lo,principal,1.,1.,std::max(4.,magnitude(point[6].val()))};
                for(int field=1;field<7;++field) {
                    const auto error=patch.polynomials[field].error(magnitude(dr),magnitude(dw));
                    const double factor=field==3 || field==5 ? gap_scale : 1.;
                    if(error*factor>tolerance*reference[field]) throw Unresolved{};
                }
                branches[index].target=target.evaluate(dr,dw);
                branches[index].patch=int(patches.size());
                patches.push_back(std::move(patch));
                return index;
            } catch(const Unresolved&) {}
        }
        if(radial_level>19 || wall_level>19 || patches.size()>600000) throw std::runtime_error("Atlas subdivision budget");
        const bool split_r=radial_level<=wall_level+1;
        const auto coord=split_r?radial:wall,mid=split_r?cr:cw;
        const ::Box low(coord.lo,mid.hi),high(mid.lo,coord.hi);
        const int first=add(split_r?low:radial,split_r?wall:low,radial_level+split_r,wall_level+!split_r);
        const int second=add(split_r?high:radial,split_r?wall:high,radial_level+split_r,wall_level+!split_r);
        branches[index].target=united(branches[first].target,branches[second].target);
        branches[index].low=first;
        branches[index].high=second;
        return index;
    }

    void lookup(int index,Box target,Box wall,Values& output,bool& found) const {
        const auto& node=branches[index];
        if(separated(node.wall,wall) || separated(node.target,target)) return;
        if(node.patch<0) {
            lookup(node.low,target,wall,output,found);
            lookup(node.high,target,wall,output,found);
            return;
        }
        const auto& patch=patches[node.patch];
        const auto clipped_wall=intersect(patch.wall,wall),dw=clipped_wall-patch.center_w;
        auto radial=patch.radial;
        const auto& map=patch.polynomials[0];
        for(int iteration=0;iteration<4;++iteration) {
            const auto dr=radial-patch.center_r;
            if(separated(map.evaluate(dr,dw),target)) return;
            const double middle=radial.lo+(radial.hi-radial.lo)*0.5;
            const auto displacement=map.evaluate(Box(middle)-patch.center_r,dw)-target;
            auto descent=-map.derivative(dr,dw);
            if(!corrected) descent.lo=std::max(descent.lo,0x1p-10);
            if(descent.lo<=0) throw std::runtime_error("Unresolved leaf radial slope");
            if(descent.lo>descent.hi) throw std::runtime_error("Monotonicity certificate discrepancy");
            const auto contracted=Box(middle)+displacement/descent;
            if(separated(radial,contracted)) return;
            const auto next=intersect(radial,contracted);
            if(next.lo==radial.lo && next.hi==radial.hi) break;
            radial=next;
        }
        const auto dr=radial-patch.center_r, sine=root(clipped_wall);
        for(int field=1;field<=6;++field) {
            auto value=patch.polynomials[field].evaluate(dr,dw);
            if(field==3 || field==5) value=value*sine;
            output[field-1]=found?united(output[field-1],value):value;
        }
        found=true;
    }
public:
    Atlas(Source& geometry,double accuracy,bool on_ray=false):source(geometry),tolerance(accuracy),corrected(on_ray) {
        root_index=add(::Box::hull(corrected?energy_interval::ratio(1,1024) : ::Box(0),1),::Box::hull(0,energy_interval::ratio(1,4)),0,0);
    }
    std::size_t size() const { return patches.size(); }
    Values evaluate(Box target,Box wall) const {
        Values values{};
        bool found=false;
        lookup(root_index,target,wall,values,found);
        if(!found) throw std::runtime_error("Inverse missing");
        return values;
    }
};
}
