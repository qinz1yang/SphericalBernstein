    static std::vector<::Box> knots(int count) {
        std::vector<::Box> result(spline_degree,0);
        for(int index=0;index<=count;++index) result.push_back((1-cosine_knot(index,count))/::Box(2));
        result.insert(result.end(),spline_degree,::Box(1));
        return result;
    }

    BasisList basis(const std::vector<::Box>& knots,const std::vector<Box>& binary,int count,const ::Box& extent) const {
        BasisList result;
        for(int span=0;span<count;++span) {
            const int knot=span+spline_degree;
            if(knots[knot+1].hi<extent.lo || knots[knot].lo>extent.hi) continue;
            const Box point(::Box::intersect(extent,energy_interval::hull(knots[knot],knots[knot+1])));
            BasisSpan entry{span,{}};
            RowWeights weights{};
            weights[0]=1;
            for(int level=1;level<=spline_degree;++level) {
                Box carry;
                for(int index=0;index<level;++index) {
                    const auto left=binary[knot+index+1-level],right=binary[knot+index+1];
                    const auto fraction=intersect((point-left)/(right-left),Box(0,1));
                    const auto old=weights[index];
                    weights[index]=intersect(carry+(1-fraction)*old,Box(0,1));
                    carry=fraction*old;
                }
                weights[level]=carry;
                if(spline_degree-level<=degree) entry.weights[spline_degree-level]=weights;
            }
            result.push_back(entry);
        }
        if(result.empty()) throw std::runtime_error("Ray spline knot coverage");
        return result;
    }

    template<class Entry>
    static Box combine(const RowWeights& weights,int last,Entry entry) {
        const Box center(entry(last/2).lo);
        Box bounds=entry(0),value=center;
        for(int index=0;index<=last;++index) {
            const Box point=entry(index);
            value=value+weights[index]*(point-center);
            bounds={std::min(bounds.lo,point.lo),std::max(bounds.hi,point.hi)};
        }
        return intersect(bounds,value);
    }

