import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerTruth
import Formalizations.CHBracket.RelativeMeet
import Formalizations.CHBracket.RelativeIndex

/-!
# The two readings of a representative

The ground sees a set of representatives. These are precisely
the function graphs of the inner structure, viewed as elements
of the transitive source. The range need not have a fixed bound there.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}
open YesMetaZFC.SetTheory.LargeCardinal

namespace Index
variable {W : Frame (S := S) κ} (P : Index W)

abbrev Rep := Nu_rep_m (kp_pair_l W.base) P.carrier

theorem functions_exist : ∃ L, ∀ f, S.mem f L ↔ S.mem f W.U ∧ Fn0_d P.I W.U f := by
  have Z := W.zf
  let A := P.I
  let X := W.U
  obtainₛ L, h := ⟪f ∈ X | fn0_sat_l(A,X,f)⟫
  exact ⟨_,h⟩

def functions := P.functions_exist.choose
theorem functions_iff (f) : S.mem f P.functions ↔ S.mem f W.U ∧ Fn0_d P.I W.U f :=
  P.functions_exist.choose_spec f

def raw (f : P.Rep) : S.Domain := f.graph.val

theorem raw_mem (f : P.Rep) : S.mem (P.raw f) P.functions := by
  refine (P.functions_iff _).mpr ⟨f.graph.property,?_,?_,?_⟩
  · intro p m
    let b : W.X.Domain := ⟨_,W.down f.graph.property m⟩
    obtain ⟨x,y,t⟩ := f.function.1 _ (show W.X.mem b f.graph from m)
    exact ⟨x.val,(f.domain x).mpr ⟨y,b,t,m⟩,y.val,y.property,(W.pair_iff _ _ _).mp t⟩
  · intro i m
    let j : W.X.Domain := ⟨_,W.down P.i_mem m⟩
    obtain ⟨x,h⟩ := (f.domain j).mp m
    exact ⟨_,x.property,(W.entry_iff j x f.graph).mp h⟩
  intro i m x b y c h k
  let j : W.X.Domain := ⟨_,W.down P.i_mem m⟩
  exact congrArg W.forget (f.function.2 j ⟨_,b⟩ ⟨_,c⟩
    ((W.entry_iff _ _ _).mpr h) ((W.entry_iff _ _ _).mpr k))

theorem realize {f} (m : S.mem f P.functions) : ∃ v : P.Rep, P.raw v = f := by
  obtain ⟨h,k⟩ := (P.functions_iff _).mp m
  let g : W.X.Domain := ⟨_,h⟩
  have d := fn0_function_l W.kp k
  refine ⟨⟨g,⟨?_,?_⟩,?_⟩,rfl⟩
  · intro p b
    obtain ⟨x,a,y,t,u⟩ := k.1 _ b
    exact ⟨⟨_,W.down P.i_mem a⟩,⟨_,t⟩,(W.pair_iff _ _ _).mpr u⟩
  · intro i x y b c
    exact Subtype.ext (d.1.2 _ _ _ ((W.entry_iff i x g).mp b) ((W.entry_iff i y g).mp c))
  intro i
  constructor
  · intro b
    obtain ⟨y,t,u⟩ := k.2.1 i.val b
    exact ⟨⟨_,t⟩,(W.entry_iff i _ g).mpr u⟩
  rintro ⟨y,t⟩
  exact (k.bound_l ((W.entry_iff i y g).mp t)).1

theorem rep_of_function {B F : W.X.Domain} (h : Fn0_d P.carrier B F) :
    ∃ f : P.Rep, f.graph = F :=
  ⟨⟨F,(fn0_function_l W.base h).1,(fn0_function_l W.base h).2.1⟩,rfl⟩

end Index
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
