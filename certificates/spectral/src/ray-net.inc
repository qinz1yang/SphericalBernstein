class RaySpline {
    static constexpr int spline_degree=13;
    using Coefficients=std::vector<::Box>;
    using RowWeights=std::array<Box,spline_degree+1>;
    struct BasisSpan { int start; std::array<RowWeights,input_order+1> weights; };
    using BasisList=std::vector<BasisSpan>;
    struct Section { std::array<std::array<std::vector<Box>,input_order+1>,input_order+1> lines; Line stretch,gate; };
    int rows,columns,degree;
    ::Box tau,gate;
    std::vector<::Box> row_knots,col_knots;
    std::vector<Box> row_binary,col_binary;
    std::array<std::array<std::vector<Box>,input_order+1>,input_order+1> derivatives;
    std::map<Key,Section> sections;
    std::map<Key,BasisList> angles;
    bool repaired;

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

    const Section& section(const ::Box& extent) {
        const Key key{extent.lo,extent.hi};
        if(const auto iter=sections.find(key);iter!=sections.end()) return iter->second;
        ::order=degree;
        ::Series radius=extent;
        radius.term[1][0]=1;
        const auto denominator=[&](::Box scale) { return ::Series(scale)+(1-::Series(scale))*radius; };
        auto stretch=radius/denominator(tau);
        stretch.term[0][0]=Profiles::map_range(extent,tau);
        const auto scaling=::power(denominator(gate),-1);
        const auto spans=basis(row_knots,row_binary,rows,stretch.val());
        Section result{{},row_line(stretch,degree,false),row_line(scaling*::sq(scaling),degree,false)};
        for(int dr=0;dr<=degree;++dr) for(int dc=0;dr+dc<=degree;++dc) {
            const int width=columns+spline_degree-dc;
            auto& line=result.lines[dr][dc];
            line.resize(width);
            const auto& controls=derivatives[dr][dc];
            for(int col=0;col<width;++col) {
                bool found=false;
                for(const auto& entry:spans) {
                    const Box bound=combine(entry.weights[dr],spline_degree-dr,[&](int index){ return controls[(entry.start+index)*width+col]; });
                    line[col]=found?Box(std::min(line[col].lo,bound.lo),std::max(line[col].hi,bound.hi)):bound;
                    found=true;
                }
            }
        }
        if(sections.size()>768) sections.clear();
        return sections.emplace(key,std::move(result)).first->second;
    }
public:
    RaySpline(const std::string& path,int order_input,bool repair):degree(order_input),repaired(repair) {
        std::ifstream input(path);
        std::string tag;
        int input_degree;
        if(!(input>>tag>>rows>>columns>>input_degree) || tag!="NORMAL_SPLINE_Q" || rows!=256 || columns!=192
           || input_degree!=spline_degree) throw std::runtime_error("Ray model format");
        tau=read_wide(input); gate=read_wide(input);
        row_knots=knots(rows); col_knots=knots(columns);
        for(const auto& point:row_knots) row_binary.push_back(Box(point));
        for(const auto& point:col_knots) col_binary.push_back(Box(point));
        const int height=rows+spline_degree,width=columns+spline_degree;
        Coefficients radial(height*width);
        for(int row=0;row<height;++row) {
            if(row<3) {
                const auto point=read_wide(input);
                std::fill(radial.begin()+row*width,radial.begin()+(row+1)*width,point);
            } else for(int col=0;col<width;++col) radial[row*width+col]=read_wide(input);
        }
        if(input>>tag) throw std::runtime_error("Trailing ray controls");
        for(int dr=0;dr<=degree;++dr) {
            auto angular=radial;
            for(int dc=0;dr+dc<=degree;++dc) {
                const int stride=width-dc;
                auto& net=derivatives[dr][dc];
                for(const auto& point:angular) net.push_back(Box(point));
                if(dr+dc==degree) break;
                Coefficients next((height-dr)*(stride-1));
                for(int col=0;col<stride-1;++col) {
                    const ::Box factor=::Box(spline_degree-dc)/(::Box(dc+1)*(col_knots[col+spline_degree+1]-col_knots[col+dc+1]));
                    for(int row=0;row<height-dr;++row) next[row*(stride-1)+col]=factor*(angular[row*stride+col+1]-angular[row*stride+col]);
                }
                angular.swap(next);
            }
            if(dr==degree) break;
            Coefficients next((height-dr-1)*width);
            for(int row=0;row<height-dr-1;++row) {
                const ::Box factor=::Box(spline_degree-dr)/(::Box(dr+1)*(row_knots[row+spline_degree+1]-row_knots[row+dr+1]));
                for(int col=0;col<width;++col) next[row*width+col]=factor*(radial[(row+1)*width+col]-radial[row*width+col]);
            }
            radial.swap(next);
        }
    }

    Series value(::Box radial,::Box angular) {
        const auto& sec=section(radial);
        const Key key{angular.lo,angular.hi};
        if(!angles.count(key)) angles.emplace(key,basis(col_knots,col_binary,columns,angular));
        const auto& spans=angles.at(key);
        Series result,flat,delta,scale;
        for(int index=0;index<=degree;++index) {
            scale.term[index][0]=sec.gate[index];
            if(index) delta.term[index][0]=sec.stretch[index];
        }
        for(int dr=degree;dr>=0;--dr) {
            Series line;
            for(int dc=0;dc+dr<=degree;++dc) {
                const auto& controls=sec.lines[dr][dc];
                bool found=false;
                for(const auto& span:spans) {
                    auto bound=combine(span.weights[dc],spline_degree-dc,[&](int index) { return controls[span.start+index]; });
                    auto& jet=line.term[0][dc];
                    jet=found?Box(std::min(jet.lo,bound.lo),std::max(jet.hi,bound.hi)):bound;
                    found=true;
                }
            }
            result=result*delta+line;
            if(repaired) flat=flat*delta+Series(sec.lines[dr][0][0]);
        }
        if(repaired) {
            static const ::Box end=(1-cosine_knot(1,256))/::Box(128),begin=end/::Box(4);
            if(end.hi>=row_knots[spline_degree+1].lo) throw std::runtime_error("Repair collar escapes first span");
            const auto stretched=Profiles::map_range(radial,tau);
            if(stretched.hi<=begin.lo) result=flat;
            else if(stretched.lo<end.hi) {
                ::order=degree;
                ::Series radius=radial;
                radius.term[1][0]=1;
                auto coordinate=radius/(::Series(tau)+(1-::Series(tau))*radius);
                coordinate.term[0][0]=stretched;
                const auto cutoff=collar_bounds::cutoff((coordinate-::Series(begin))/::Series(end-begin));
                Series weight;
                for(int index=0;index<=degree;++index) weight.term[index][0]=Box(cutoff.term[index][0]);
                result=flat+weight*(result-flat);
            }
        }
        return scale*result;
    }
};

inline Series angle_quotient(const Series& argument) {
    if(argument.val().hi>0.5 || argument.val().lo<-0.5) throw Unresolved{};
    static const auto coefficients=[] {
        std::array<std::array<Box,40>,input_order+1> result{};
        for(int derivative=0;derivative<=input_order;++derivative) {
            long choose=1;
            for(int index=derivative;index<40;++index) {
                result[derivative][index]=Box(index%2?-choose:choose)/(2*index+1);
                choose=choose*(index+1)/(index+1-derivative);
            }
        }
        return result;
    }();
    std::vector<Box> normalized(order+1);
    for(int derivative=0;derivative<=order;++derivative) {
        Box value(-65536,65536);
        for(int index=39;index>=derivative;--index) value=value*argument.val()+coefficients[derivative][index];
        normalized[derivative]=value;
    }
    return compose_series(argument,normalized);
}
