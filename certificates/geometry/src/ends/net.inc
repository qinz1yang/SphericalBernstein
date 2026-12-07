class FullSpline {
    static constexpr int spline_degree=13, rows=512, bands=96, bins=64;
    using RowWeights=std::array<Box,spline_degree+1>;
    struct BasisSpan { int start; std::array<RowWeights,input_order+1> weights; };
    using BasisList=std::vector<BasisSpan>;
    using Lines=std::array<Line,bands>;
    int degree;
    ::Box tau;
    std::vector<::Box> mesh;
    std::vector<Box> binary;
    std::array<std::vector<Box>,input_order+1> controls;
    std::map<Key,Lines> sections,angles;
    std::array<std::vector<std::vector<Box>>,bins> polynomial;
#include "radial.inc"

    static long choose(int n,int k) {
        long result=1;
        for(int j=0;j<k;++j) result=result*(n-j)/(j+1);
        return result;
    }
    void prepare_bin(int bin) {
        const mpq_class center(2*bin+1,2*bins);
        std::vector<mpq_class> even{1},odd{1};
        auto& table=polynomial[bin];
        for(int band=0;band<bands;++band){
            table.emplace_back();
            for(const auto& value:odd) table.back().emplace_back(::Box::rational(value));
            const int ell=2*band+1;
            even.emplace_back(); odd.emplace_back();
            for(int index=band+1;index>=0;--index){
                even[index]=((2*ell+1)*(center*odd[index]+(index?odd[index-1]:mpq_class(0)))-ell*even[index])/(ell+1);
                odd[index]=((2*ell+3)*even[index]-(ell+1)*odd[index])/(ell+2);
            }
        }
    }
    const Lines& angular(::Box extent){
        Key key{extent.lo,extent.hi};
        if(auto iter=angles.find(key);iter!=angles.end()) return iter->second;
        Box bound=intersect(Box(extent),Box(0,1));
        Lines result{};
        int first=std::min(bins-1,int(bound.lo*bins));
        for(int bin=first;bin<bins && double(bin)/bins<=bound.hi;++bin){
            if(polynomial[bin].empty()) prepare_bin(bin);
            const Box offset=intersect(bound,Box(double(bin)/bins,double(bin+1)/bins))-double(2*bin+1)/(2*bins);
            for(int band=0;band<bands;++band) for(int deriv=0;deriv<=degree;++deriv){
                Box value;
                for(int index=band;index>=deriv;--index)
                    value=value*offset+double(choose(index,deriv))*polynomial[bin][band][index];
                auto& entry=result[band][deriv];
                entry=bin==first?value:Box(std::min(value.lo,entry.lo),std::max(value.hi,entry.hi));
            }
        }
        if(angles.size()>2048) angles.clear();
        return angles.emplace(key,result).first->second;
    }
    const Lines& radial(::Box extent){
        Key key{extent.lo,extent.hi};
        if(auto iter=sections.find(key);iter!=sections.end()) return iter->second;
        ::order=degree;
        ::Series radius=extent; radius.term[1][0]=1;
        ::Series denom=::Series(tau)+(1-::Series(tau))*radius;
        auto stretch=radius/denom;
        auto scaling=::power(denom,-1);
        auto factor=scaling*::sq(scaling);
        auto active=basis(mesh,binary,rows,Profiles::map_range(extent,tau));
        stretch.term[0][0]=0;
        std::array<Line,input_order+1> mix{};
        for(int deriv=0;deriv<=degree;++deriv){
            mix[deriv]=row_line(factor,degree,false);
            factor=factor*stretch;
        }
        Lines result{};
        for(int band=0;band<bands;++band) for(int deriv=0;deriv<=degree;++deriv){
            Box range; bool found=false;
            for(const auto& span:active){
                auto value=combine(span.weights[deriv],spline_degree-deriv,[&](int idx){return controls[deriv][(span.start+idx)*bands+band];});
                range=found?Box(std::min(range.lo,value.lo),std::max(range.hi,value.hi)):value;
                found=true;
            }
            for(int index=deriv;index<=degree;++index) result[band][index]=result[band][index]+range*mix[deriv][index];
        }
        if(sections.size()>2048) sections.clear();
        return sections.emplace(key,result).first->second;
    }
public:
    void load_family(const char* filename){
        std::ifstream matrix(filename);
        std::string lower_word,upper_word;
        if(!(matrix>>lower_word>>upper_word))throw std::runtime_error("family parameter");
        const mpq_class lower=::decimal_rational(lower_word),upper=::decimal_rational(upper_word);
        if(lower>upper)throw std::runtime_error("family parameter");
        moving_parameter=Box(Binary(::Box::rational(lower)).lo,Binary(::Box::rational(upper)).hi);
        const auto origin=controls;
        std::array<std::vector<Box>,31> bernstein;
        size_t entries=0;
        for(const auto& tier:origin)entries+=tier.size();
        for(auto& tier:bernstein)tier.resize(entries);
        for(int index=0;index<=30;++index){
            std::string path,tag;
            if(!(matrix>>path))throw std::runtime_error("family path");
            std::array<Box,31> weights;
            for(auto& weight:weights){
                std::string word;
                if(!(matrix>>word))throw std::runtime_error("family weight");
                weight=Box(::Box::rational(::decimal_rational(word)));
            }
            std::ifstream profile(path);
            int spans,degree_in,band_count;
            if(!(profile>>tag>>spans>>degree_in>>band_count) || tag!="CARTAN_BAND_FULL_Q1" || spans!=rows || degree_in!=13 || band_count!=bands)throw std::runtime_error("family node");
            const auto stretch=read_wide(profile);
            if(stretch.lo!=tau.lo || stretch.hi!=tau.hi)throw std::runtime_error("family stretch");
            std::vector<::Box> net((rows+13)*bands);
            for(int band=0;band<bands;++band)for(int row=std::min(3*band,14);row<rows+13;++row)net[row*bands+band]=read_wide(profile);
            if(profile>>tag)throw std::runtime_error("trailing node data");
            size_t offset=0;
            for(int deriv=0;deriv<=degree;++deriv){
                for(size_t item=0;item<net.size();++item){
                    const Box delta=Box(net[item])-origin[deriv][item];
                    for(int position=0;position<=30;++position)bernstein[position][offset+item]=bernstein[position][offset+item]+weights[position]*delta;
                }
                offset+=net.size();
                if(deriv==degree)break;
                std::vector<::Box> next((rows+12-deriv)*bands);
                for(int row=0;row<rows+12-deriv;++row){
                    const auto factor=::Box(13-deriv)/(::Box(deriv+1)*(mesh[row+14]-mesh[row+1+deriv]));
                    for(int band=0;band<bands;++band)next[row*bands+band]=factor*(net[(row+1)*bands+band]-net[row*bands+band]);
                }
                net.swap(next);
            }
        }
        std::string extra;
        if(matrix>>extra)throw std::runtime_error("trailing family data");
        if(!matrix.eof())throw std::runtime_error("family read error");
        size_t offset=0;
        for(auto& tier:controls)for(auto& item:tier){
            auto range=bernstein.front()[offset];
            for(const auto& row:bernstein){range.lo=std::min(range.lo,row[offset].lo);range.hi=std::max(range.hi,row[offset].hi);}
            item=item+range;
            ++offset;
        }
    }

    explicit FullSpline(int derivatives):degree(derivatives),mesh(knots(rows)){
        for(const auto& val:mesh) binary.emplace_back(val);
        std::ifstream input("tables/ordinate-00.profile");
        std::string tag; int spans,order_in,count;
        if(!(input>>tag>>spans>>order_in>>count) || tag!="CARTAN_BAND_FULL_Q1" || spans!=rows || order_in!=13 || count!=bands) throw std::runtime_error("Full profile header");
        tau=read_wide(input);
        std::vector<::Box> net((rows+13)*bands);
        for(int band=0;band<bands;++band) for(int row=std::min(3*band,14);row<rows+13;++row) net[row*bands+band]=read_wide(input);
        if(input>>tag) throw std::runtime_error("Trailing full profile");
        for(int deriv=0;deriv<=degree;++deriv){
            for(const auto& val:net) controls[deriv].emplace_back(val);
            if(deriv==degree) break;
            std::vector<::Box> next((rows+12-deriv)*bands);
            for(int row=0;row<rows+12-deriv;++row){
                auto factor=::Box(13-deriv)/(::Box(deriv+1)*(mesh[row+14]-mesh[row+1+deriv]));
                for(int band=0;band<bands;++band) next[row*bands+band]=factor*(net[(row+1)*bands+band]-net[row*bands+band]);
            }
            net.swap(next);
        }
        if(barrier_matrix.empty())throw std::runtime_error("Missing barrier matrix");
        load_family(barrier_matrix.c_str());
    }
    Series value(::Box sb,::Box vb){
        const auto& row=radial(sb);
        const auto& col=angular(vb);
        Series result;
        for(int dr=0;dr<=degree;++dr) for(int dc=0;dr+dc<=degree;++dc) for(int band=0;band<bands;++band)
            result.term[dr][dc]=result.term[dr][dc]+row[band][dr]*col[band][dc];
        return result;
    }
};
