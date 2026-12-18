import LaverLetters
import PureWindows

/-! Predensity of internal finite covers of Laver conditions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Outside_d / outside_m (r L j) in M :=
  ⟪∃ x ∈ r, ∀ i ∈ j, ∀ p, entry_sat_l(i,p,L) → x ∉ p⟫

/-- A finite union covers a Laver condition only if some member
is compatible with it. Otherwise successively extend one node out
of all the trees. No disjointness of the trees is required. -/
theoremₛ finite_cover (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hk : M.mem k ω) (fn : M.IsSetFunctionFromTo pairs L k A)
    (hr : M.mem r A) (cover : ∀ x, M.mem x r → ∃ i p, Entry_d M i p L ∧ M.mem x p) :
    ∃ i p, Entry_d M i p L ∧ ∃ q, M.mem q A ∧ Entry_d M q r T ∧ Entry_d M q p T := by
  apply Classical.byContradiction
  intro no
  have outside : ∀ j, M.mem j ω → Outside_d M r L j := by
    apply hw.induction (Outside_d M r L)
    · obtainₛ X,law := ⟪j ∈ ω | outside_sat_l(r,L,j)⟫
      exact ⟨X,law⟩
    · intro o empty
      obtain_dep ⟨_,_,x,tr⟩ := trees Z pos hr
      exact ⟨x,tr.1,fun i hi => (empty i hi).elim⟩
    rintro j _ ⟨x,hx,avoid⟩ l jl
    have next : ∃ y, M.mem y r ∧ M.MemberSubset x y ∧ ∀ p, Entry_d M j p L → ¬ M.mem y p := by
      by_cases used : ∃ p, Entry_d M j p L
      · obtain_dep ⟨p,jp⟩ := used
        have hp := fn.output_mem_of_pairMember jp
        apply Classical.byContradiction
        intro bad
        have inc y (hy : M.mem y r) (xy : M.MemberSubset x y) : M.mem y p := Classical.byContradiction fun miss =>
          bad ⟨y,hy,xy,fun t jt => fn.1.2 j p t jp jt ▸ miss⟩
        obtain_dep ⟨q,hq,qr,qp⟩ := cone_below Z hw pos m hr hp hx inc
        exact no ⟨j,p,jp,q,hq,(pos.2.2.2 q r).mpr ⟨hq,hr,qr⟩,(pos.2.2.2 q p).mpr ⟨hq,hp,qp⟩⟩
      exact ⟨x,hx,fun _ h => h,fun p jp => (used ⟨p,jp⟩).elim⟩
    obtain_dep ⟨y,hy,xy,fresh⟩ := next
    refine ⟨y,hy,?_⟩
    intro i hi p ip yp
    rcases (jl i).mp hi with lt | eq
    · exact avoid i lt p ip ((trees Z pos (fn.output_mem_of_pairMember ip)).2.1.2 y yp x
        ((trees Z pos hr).2.1.1 x hx) xy)
    exact fresh p (Z.1.eq_of_same_members i j eq ▸ ip) yp
  obtain_dep ⟨x,hx,miss⟩ := outside k hk
  obtain_dep ⟨i,p,ip,xp⟩ := cover x hx
  exact miss i (fn.input_mem_of_pairMember ip) p ip xp

end Laver
end InfinitaryCombinatorics.CountableSupport
