#include <csignal>
#ifndef GRAPH_BOUNDS
#error "lower evaluates the center through data/graph.table and must be built with -DGRAPH_BOUNDS"
#endif
#include "axial.hpp"
#include "decimal.hpp"
#include "band.hpp"
#include "centered.hpp"
#ifdef GRAPH_BOUNDS
#include "graph_table.hpp"
#endif
#include <iostream>

using Small=std::array<std::array<Binary,5>,5>;
static Cell enclosing(Interval range) {
    Cell cell(range);
    mpz_class point=(range.lo+range.hi)>>1;
    cell.middle={point,point};
    return cell;
}
static Binary power(Binary value,int exponent) {
    Binary result=1;
    for(int count=0;count<exponent;++count) result=result*value;
    return result;
}
static double magnitude(Binary value) {return std::max(value.hi,-value.lo);}
struct Axis {
    Binary coordinate, derivative, sine, cosine, reduced;
    std::array<Binary,3> moment;
};
static Axis axis(int index,int count,int sub,int divisions,bool radial) {
    const int degree=radial ? (index==0 ? 4 : (index==count-1 ? AXIAL-1 : 0)) : (index==count-1 ? 1 : 0);
    const bool reverse=index==count-1;
    const int small=index*divisions+sub, size=count*divisions;
    const Binary coordinate(double(small)/size,double(small+1)/size);
    const auto factor=2/(1+square(coordinate));
    const auto sine=coordinate*factor;
    const auto cosine=(1-coordinate)*(1+coordinate)*factor/2;
    const auto jacobian=radial ? factor : factor/3;
    const Binary den=1+square(coordinate);
    const auto norm_sin=(radial && index==0) ? factor/count : sine;
    const auto norm_cos=reverse ? ((1+coordinate)/den)/count : cosine;
    const auto reduced=(radial ? power(norm_sin,4)*power(norm_cos,AXIAL-1) : norm_cos)*jacobian;
    std::array<Binary,3> moments;
    const int step=reverse ? divisions-1-sub : sub;
    const Binary left=double(step)/divisions,right=double(step+1)/divisions;
    for(int order=0;order<=2;++order) {
        int exponent=degree+order+1;
        moments[order]=(degree+1)*(power(right,exponent)-power(left,exponent))/exponent;
    }
    if(reverse) {
        moments[2]=moments[0]-2*moments[1]+moments[2];
        moments[1]=moments[0]-moments[1];
    }
    return {coordinate,jacobian,sine,cosine,reduced,moments};
}
static Interval sine_squared(const Interval& endpoint) {
    return square(2*endpoint/(1+square(endpoint)));
}
static Cell model_cell(int index,int count,bool radial,const Model& model) {
    auto point=[&](int numerator) {
        auto value=sine_squared(Interval(numerator)/Interval(count));
        return radial ? Profiles::map_range(value,model.tau) : value;
    };
    auto cell=enclosing(Interval::intersect(Interval::hull(point(index),point(index+1)),Interval::hull(0,1)));
    return cell;
}

struct Shape {int axis,edge; Binary offset,slope;};
struct Assembly {
    int nx,ny,sub,shift;
    Binary potential_multiplier=1;
    Model model{BASE_MODEL};
    Profiles profiles{model};
#ifdef GRAPH_BOUNDS
    Table changes{"data/graph.table"};
    std::vector<Binary> coordinates;
#endif
    std::vector<Axis> ys;
    std::vector<Data> angles;
    std::vector<Axis> xs;
    std::vector<Data> radials;
    Band band;
    Assembly(int radial,int angular,int divisions,int spectral_shift):nx(radial),ny(angular),sub(divisions),shift(spectral_shift),band((2*ny-1)*nx-ny,2*ny+1) {
        for(int index=0;index<ny*sub;++index) {
            ys.push_back(axis(index/sub,ny,index%sub,sub,false));
            auto cell=model_cell(index,ny*sub,false,model);
            const auto evaluated=profiles.angular(cell);
            Data data{Binary(cell.box),Binary(cell.middle),{},{},{},{}};
            data.range.hi=std::min(1.,data.range.hi);
            for(const auto& row:evaluated.basis) data.rows.push_back(full(row));
            for(const auto& row:evaluated.centers) data.centers.push_back(full(row));
            angles.push_back(std::move(data));
        }
    }
    void prepare(int index) {
        xs.clear();radials.clear();
#ifdef GRAPH_BOUNDS
        coordinates.clear();
#endif
        for(int part=0;part<sub;++part) {
            xs.push_back(axis(index,nx,part,sub,true));
            auto cell=model_cell(index*sub+part,nx*sub,true,model);
#ifdef GRAPH_BOUNDS
            coordinates.emplace_back(cell.box);
#endif
            auto radial=profiles.radial(cell,3);
            Data data{Binary(radial.s),Binary(radial.center),full(radial.height),full(radial.height_center),{}, {}};
            data.range.hi=std::min(1.,data.range.hi);
            for(const auto& gate:radial.gates) data.rows.push_back(full(gate));
            for(const auto& gate:radial.gates_center) data.centers.push_back(full(gate));
            radials.push_back(std::move(data));
        }
    }
    int horizontal(int row,int col) const {return row*(2*ny-1)+col-1;}
    int vertical(int row,int col) const {return (row-1)*(2*ny-1)+ny-1+col;}
    void cell(int row,int col) {
        std::vector<Shape> shapes;
        if(row>0) shapes.push_back({0,vertical(row,col),-Binary(1)/(row==nx-1 ? AXIAL : 1),Binary(1)/(row==nx-1 ? AXIAL : 1)});
        if(row<nx-1) shapes.push_back({0,vertical(row+1,col),0,Binary(1)/(row==0 ? 5 : 1)});
        shapes.push_back({1,col ? horizontal(row,col) : -1,-Binary(1)/(col==ny-1 ? 2 : 1),Binary(1)/(col==ny-1 ? 2 : 1)});
        if(col<ny-1) shapes.push_back({1,horizontal(row,col+1),0,1});
        const int count=shapes.size();
        Small gram{};
        double potential_max=0, potential_min=INFINITY, dual_max=0;
        Binary potential_mean;
        for(int first=0;first<sub;++first) for(int second=0;second<sub;++second) {
            const auto& radial=radials[first];
            const auto& angular=angles[col*sub+second];
            const auto& horizontal_axis=xs[first];
            const auto& vertical_axis=ys[col*sub+second];
            auto geom=centered(radial,angular);
#ifdef GRAPH_BOUNDS
            changes.apply(geom,coordinates[first],angular.range);
#endif
            const auto reduced=horizontal_axis.reduced*vertical_axis.reduced;
            const auto pot=geom.mass*(potential_multiplier*geom.potential+shift)*reduced;
            potential_max=std::max(potential_max,pot.hi);
            potential_min=std::min(potential_min,pot.lo);
            const auto step_x=horizontal_axis.derivative/nx;
            const auto step_y=horizontal_axis.sine*vertical_axis.derivative/ny;
            auto xx=geom.cov_bb*square(step_x)/reduced;
            auto yy=geom.cov_dd*square(step_y)/reduced;
            auto xy=geom.cov_bd*horizontal_axis.cosine*vertical_axis.sine*vertical_axis.cosine*step_x*step_y/reduced;
            dual_max=std::max(dual_max,(Binary(std::max(xx.hi,yy.hi))+magnitude(xy)).hi);
            const std::array<std::array<Binary,3>,2> moments={horizontal_axis.moment,vertical_axis.moment};
            potential_mean=potential_mean+moments[0][0]*moments[1][0]*pot;
            for(int i=0;i<count;++i) for(int j=0;j<=i;++j) {
                const auto& a=shapes[i]; const auto& b=shapes[j];
                const auto& m=moments[a.axis];
                Binary integral;
                if(a.axis==b.axis) integral=(a.offset*b.offset*m[0]+(a.offset*b.slope+a.slope*b.offset)*m[1]+a.slope*b.slope*m[2])*moments[1-a.axis][0]*(a.axis ? yy : xx);
                else integral=(a.offset*m[0]+a.slope*m[1])*(b.offset*moments[b.axis][0]+b.slope*moments[b.axis][1])*xy;
                gram[i][j]=gram[i][j]+integral;
            }
        }
        Binary loss=Binary(potential_max)*dual_max/2;
        Binary center_cost=potential_max;
        const Binary spread=(Binary(potential_max)-potential_min)/2;
        const double epsilon=(spread*root(Binary(dual_max)*potential_max/2)).hi;
        if(epsilon>0 && potential_mean.hi+epsilon<potential_max) {
            center_cost=potential_mean.hi+Binary(epsilon);
            loss=loss+square(spread)*dual_max/(2*Binary(epsilon));
        }
        if(loss.hi>=1) {std::cerr<<"Variance loss not below 1 at "<<row<<","<<col<<'\n';throw Unresolved{};}
        Small inverse{};
        for(int i=0;i<count;++i) {
            for(int j=0;j<i;++j) {
                const double mid=(gram[i][j].hi+gram[i][j].lo)/2;
                const auto radius=magnitude(gram[i][j]-mid);
                const double scale=std::sqrt(gram[i][i].hi/gram[j][j].hi);
                gram[i][i]=gram[i][i]+Binary(radius)*scale;
                gram[j][j]=gram[j][j]+Binary(radius)/scale;
                gram[i][j]=gram[j][i]=mid;
            }
            inverse[i][i]=1;
        }
        for(int i=0;i<count;++i) gram[i][i]=gram[i][i].hi;
        for(int pivot=0;pivot<count;++pivot) {
            auto diag=gram[pivot][pivot];
            for(int j=0;j<count;++j) {
                gram[pivot][j]=gram[pivot][j]/diag;
                inverse[pivot][j]=inverse[pivot][j]/diag;
            }
            for(int i=0;i<count;++i) if(i!=pivot) {
                auto scale=gram[i][pivot];
                for(int j=0;j<count;++j) {
                    gram[i][j]=gram[i][j]-scale*gram[pivot][j];
                    inverse[i][j]=inverse[i][j]-scale*inverse[pivot][j];
                }
            }
        }
        Binary center=-center_cost;
        std::array<Binary,4> sums{};
        for(int i=0;i<count;++i) for(int j=0;j<count;++j) {
            inverse[i][j]=inverse[i][j]*(1-loss);
            sums[i]=sums[i]+inverse[i][j];
            center=center+inverse[i][j];
        }
        if(center.lo<=0) {std::cerr<<"Cell center not positive at "<<row<<","<<col<<'\n';throw Unresolved{};}
        const Binary volume=Binary(1)/(nx*ny)/(row==0 ? 5 : (row==nx-1 ? AXIAL : 1))/(col==ny-1 ? 2 : 1);
        for(int i=0;i<count;++i) for(int j=0;j<=i;++j)
            band.add(shapes[i].edge,shapes[j].edge,volume*(inverse[i][j]-sums[i]*sums[j]/center));
    }
    int run() {
        for(int row=0;row<nx;++row) {
            prepare(row);
            for(int col=0;col<ny;++col) cell(row,col);
        }
        return band.inertia();
    }
};
static int checked_main(int argc,char** argv) {
    const bool energy=argc==7 && std::string(argv[4])=="energy";
    if(argc!=4 && argc!=5 && !energy) throw std::runtime_error("Invalid arguments");
    const int nx=decimal_natural(argv[1]),ny=decimal_natural(argv[2]),sub=decimal_natural(argv[3]);
    for(int size:{nx,ny,sub}) if(size<1 || (size&(size-1)) || size>4096) throw std::runtime_error("Invalid arguments");
    if(nx<2 || ny<2) throw std::runtime_error("Invalid arguments");
    const int shift=energy ? decimal_int(argv[6],-7,8) : (argc==5 ? decimal_int(argv[4],-7,8) : 1);
    const int denominator=energy ? decimal_natural(argv[5]) : 0;
    if(energy && (denominator<2 || denominator>4096)) throw std::runtime_error("Invalid arguments");
    rounding();
    Assembly assembly(nx,ny,sub,shift);
#ifdef GRAPH_BOUNDS
    std::cerr<<"coefficient bounds from data/graph.table: these results hold for the center only together with the containment check of that table\n";
#endif
    if(energy) assembly.potential_multiplier=Binary(denominator+1)/(denominator-1);
    const auto negatives=assembly.run();
    std::cout<<"upper negative count "<<negatives<<'\n';
    if(negatives!=2) throw NotEstablished("Upper negative count is not 2");
    return 0;
}
int main(int argc,char** argv){
    std::signal(SIGPIPE,SIG_IGN);
    try{
        const int status=checked_main(argc,argv);
        std::cout.flush();
        if(!std::cout)throw std::runtime_error("Write error on standard output");
        return status;
    }
    catch(const Unresolved&){std::cerr<<"Unresolved enclosure\n";return 2;}
    catch(const NotEstablished& error){std::cerr<<error.what()<<'\n';return 2;}
    catch(const std::exception& error){std::cerr<<error.what()<<'\n';return 1;}
    catch(...){std::cerr<<"Unexpected exception\n";return 1;}
}
