import BinaryBudget

/-! Count the next Silver front by the initial word and one free digit. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}

variable {D V W Y E C G d l f h z w c o Z₀ P F U g : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Address_d / address_m (B n l x c) in M using I :=
  ⟪∃ s a, kpair_sat_l(c,s,a) ∧ Formula.satisfies_isFunctionFromTo_iff(s,n,B) ∧
    s ⊆ x ∧ entry_sat_l(l,a,x)⟫

/-- Except for the last digit every new digit is the same on all cones. -/
def Fixed (M : Structure.{u}) (q n l : M.Domain) : Prop :=
  ∀ x y, M.mem x q → M.mem y q → ∀ i, M.mem i l → ¬ M.mem i n →
    ∀ a b, Entry_d M i a x → Entry_d M i b y → a = b

private theoremₛ address_unique (hw : M.IsOmega ω) (h : perf q)
    (fixed : Fixed M q n l) (sm : M.SuccessorOf m l)
    (hx : M.mem x q) (hy : M.mem y q)
    (lx : M.IsSequenceOfLength pairs x m) (ly : M.IsSequenceOfLength pairs y m)
    (xc : Address_d pairs B n l x c) (yc : Address_d pairs B n l y c) : x = y := by
  obtain_dep ⟨s,a,sa,fs,sx,la⟩ := xc
  obtain_dep ⟨t,d,td,_,ty,ld⟩ := yc
  obtain ⟨rfl,rfl⟩ := pairs.injective sa td
  have tr := h.2.2.1
  have fx := (at_length Z hw h.2.1 (tr.1 x hx) lx).2
  have fy := (at_length Z hw h.2.1 (tr.1 y hy) ly).2
  apply same_height Z hw h.2.1 (tr.1 x hx) (tr.1 y hy) lx ly
  intro p hp
  obtain_dep ⟨i,z,iz⟩ := fx.1.1 p hp
  have ix : Entry_d M i z x := ⟨p,iz,hp⟩
  have im := fx.input_mem_of_pairMember ix
  have iy : Entry_d M i z y := by
    by_cases inn : M.mem i n
    · obtain_dep ⟨v,_,iv⟩ := fs.2.2 i inn
      exact fx.1.2 i v z (promote sx iv) ix ▸ promote ty iv
    rcases (sm i).mp im with il | eq
    · obtain_dep ⟨v,_,iv⟩ := fy.2.2 i im
      exact fixed y x hy hx i il inn v z iv ix ▸ iv
    have same := Z.1.eq_of_same_members i l eq
    subst i
    exact fx.1.2 l a z la ix ▸ ld
  obtain_dep ⟨r,rz,hr⟩ := iy
  exact kpair_unique_l M Z.1 rz iz ▸ hr

theoremₛ fixed_thin (hw : M.IsOmega ω) (h : perf q)
    (hn : M.mem n ω) (nl : M.MemberSubset n l)
    (fixed : Fixed M q n l) (sm : M.SuccessorOf m l) : Thin_d pairs B q n m := by
  intro Y P k words prod _ cap L level
  let ρ := (((Definable.nilEnv ω).push B).push n).push l
  let φ : BinarySchema 3 := {
    code := closedₛ address_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x c : φ.denote ρ x c ↔ Address_d pairs B n l x c :=
    readₛ address_sat_l pairs Z.1 ((ρ.push x).push c)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := P) (by
    intro x hx
    obtain ⟨xq,lx⟩ := level x hx
    have fx := (at_length Z hw h.2.1 (h.2.2.1.1 x xq) lx).2
    obtain_dep ⟨s,_,fs,sx⟩ := cut Z h.2.1 hn fx (fun i hi => (sm i).mpr (.inl (nl i hi)))
    obtain_dep ⟨a,ha,la⟩ := fx.2.2 l sm.predecessor_mem
    obtain_dep ⟨c,sa⟩ := pairs.total s a
    exact ⟨c,(prod c).mpr ⟨s,words s fs,a,ha,sa⟩,(rel x c).mpr ⟨s,a,sa,fs,sx,la⟩⟩)
  obtain_dep ⟨g,hg⟩ := cap
  refine ZF.exists_compositionInjection zf pairs (first := F) ⟨fn,?_⟩ hg
  intro x y c xc yc
  obtain ⟨xq,lx⟩ := level x (fn.input_mem_of_pairMember xc)
  obtain ⟨yq,ly⟩ := level y (fn.input_mem_of_pairMember yc)
  exact address_unique Z hw h fixed sm xq yq lx ly
    ((rel x c).mp (law x c xc)) ((rel y c).mp (law y c yc))

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
