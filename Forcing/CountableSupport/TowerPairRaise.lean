import TowerPairStates

/-! The finite extension step on a single coordinate. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w
local_alias "sub" => M.MemberSubset

namespace Pairs

/-- Override a function on a set of arguments. -/
private theoremₛ override_set (fv : func v h h) (lh : M.mem l h) (T : M.Domain) :
    ∃ u, func u h h ∧ (∀ x, M.mem x h → M.mem x T → ent x l u) ∧
      ∀ x a, ent x a u → ¬ M.mem x T → ent x a v := by
  obtainₛ u,fu,law := ⟪x ∈ h ↦ a ∈ h | (x ∈ T ∧ a = l) ∨ (x ∉ T ∧ entry_sat_l(x,a,v))⟫ using pairs
  case total =>
    intro x hx
    by_cases xt : M.mem x T
    · exact ⟨l,.inl ⟨xt,rfl⟩⟩
    obtain_dep ⟨a,_,xa⟩ := fv.2.2 x hx
    exact ⟨a,.inr ⟨xt,xa⟩⟩
  case unique =>
    rintro x _ a b (⟨t,rfl⟩ | ⟨t,xa⟩) (⟨s,rfl⟩ | ⟨s,xb⟩)
    · exact rfl
    · exact (s t).elim
    · exact (t s).elim
    exact fv.1.2 x a b xa xb
  case bound =>
    rintro x a _ (⟨_,rfl⟩ | ⟨_,xa⟩)
    · exact lh
    exact fv.output_mem_of_pairMember xa
  refine ⟨u,fu,fun x hx xt => (law x l).mpr ⟨hx,.inl ⟨xt,rfl⟩⟩,?_⟩
  intro x a xa xt
  exact (((law x a).mp xa).2.resolve_left (fun t => xt t.1)).2

/-- Raise the selected vertices to l. The column at l is new.
In the old triangle, a singly raised vertex was formerly maximal, so
the unchanged endpoint already satisfies the bound. Only doubly raised
pairs require a new estimate. -/
theoremₛ raise (oh : ord h) (fv : func v h h) (sp : M.IsFunctionSpace pairs B h h)
    (fg : func G h B) (ok : Valid_d M k v G) (kl : M.mem k l) (lh : M.mem l h)
    (lt : M.mem l T) (old : ∀ x, M.mem x T → sub x k → ent x k v)
    (safe : ∀ x y c, M.mem x T → M.mem y T → M.mem x y → sub y k → Seen_d M G y x c → sub l c)
    (col : func g h h) (big : ∀ x c, ent x c g → sub l c) :
    ∃ u J, func u h h ∧ func J h B ∧ Valid_d M l u J ∧ Rises_d M v u ∧
      Tables.Copy_d M k G J ∧ (∀ x, M.mem x h → M.mem x T → ent x l u) ∧ ent l g J := by
  obtain_dep ⟨u,fu,raised,same⟩ := override_set Z fv lh T
  obtain_dep ⟨J,fj,copy,fill⟩ := Tables.splice Z fg ((sp g).mpr col) k
  have ole := oh.mem lh
  have up x a (xa : ent x a u) : sub a l := by
    by_cases xt : M.mem x T
    · have eq := fu.1.2 x a l xa (raised x (fu.input_mem_of_pairMember xa) xt)
      subst a
      exact fun _ => id
    exact fun z hz => ole.transitive k kl z (ok.1 x a (same x a xa xt) z hz)
  refine ⟨u,J,fu,fj,⟨up,raised l lh lt,?_⟩,?_,copy,raised,
    fill l lh (fun le => KP.mem_irrefl_d kp k (le k kl))⟩
  · intro x y a b c xy _ xa yb yc
    by_cases yk : sub y k
    · obtain_dep ⟨f,yf,xc⟩ := yc
      obtain_dep ⟨q,_,yq⟩ := fg.2.2 y (fu.input_mem_of_pairMember yb)
      have eq := fj.1.2 y f q yf (copy y q yk yq)
      subst f
      have label : Seen_d M G y x c := ⟨q,yq,xc⟩
      have xk := (ole.mem kl).transitive.memberSubset (yk x xy)
      by_cases xt : M.mem x T
      · by_cases yt : M.mem y T
        · exact .inl fun z hz => safe x y c xt yt xy yk label z (up x a xa z hz)
        have yv := same y b yb yt
        rcases ok.2.2 x y k b c xy yk (old x xt xk) yv label with kc | bc
        · exact .inr fun z hz => kc z (ok.1 y b yv z hz)
        exact .inr bc
      have xv := same x a xa xt
      by_cases yt : M.mem y T
      · rcases ok.2.2 x y a k c xy yk xv (old y yt yk) label with ac | kc
        · exact .inl ac
        exact .inl fun z hz => kc z (ok.1 x a xv z hz)
      exact ok.2.2 x y a b c xy yk xv (same y b yb yt) label
    obtain_dep ⟨f,yf,xc⟩ := yc
    have eq := fj.1.2 y f g yf (fill y (fu.input_mem_of_pairMember yb) yk)
    subst f
    exact .inl fun z hz => big x c xc z (up x a xa z hz)
  intro x a b xa xb
  by_cases xt : M.mem x T
  · have eq := fu.1.2 x b l xb (raised x (fu.input_mem_of_pairMember xb) xt)
    subst b
    exact fun z hz => ole.transitive k kl z (ok.1 x a xa z hz)
  have eq := fv.1.2 x a b xa (same x b xb xt)
  subst b
  exact fun _ => id

include Z in
/-- Composition needs a total intermediate vertex assignment. -/
theoremₛ rises_trans (fv : func v h h) (fu : func u h h)
    (a : Rises_d M v u) (b : Rises_d M u d) : Rises_d M v d := by
  intro x y z xy xz
  obtain_dep ⟨c,_,xc⟩ := fu.2.2 x (fv.input_mem_of_pairMember xy)
  exact fun t ht => b x c z xc xz t (a x y c xy xc t ht)

theoremₛ restrict (ol : ord l) (fv : func v h h) (fu : func u h h)
    (kl : M.mem k l) (edge : Extends_d M k l c v G u J)
    (low : Rises_d M u d) (fits : Fits_d M l J d) :
    Rises_d M v d ∧ Fits_d M k G d := by
  refine ⟨rises_trans Z fv fu edge.1 low,?_⟩
  intro x y a b r xy yk xa yb yr
  exact fits x y a b r xy (fun z hz => ol.transitive k kl z (yk z hz)) xa yb
    (copy_label edge.2.1 yk yr)

end Pairs

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
