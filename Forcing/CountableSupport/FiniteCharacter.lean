import CofinalBounds
import YesMetaZFC.Model.SetTheory.TransfiniteChoice
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.Tactic.Witness.Standard

/-! Internal finite character. Capture finite witnesses in a single
member of a chain, then use the YesMetaZFC transfinite choice theorem. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace FiniteCharacter
variable {w D E s γ G p : M.Domain}

variable (M : Structure.{u}) in
set_predicate Appears_d / appears_m (s x i) in M :=
  ⟪∃ H, entry_sat_l(i,H,s) ∧ x ∈ H⟫

/-- Take a maximum of the finitely many indices selected inside the
model. In particular, the size of p need not be standard. -/
theoremₛ capture (hw : M.IsOmega w) (seq : M.IsSequenceOfLength pairs s γ)
    (mono : ∀ i H j A, Entry_d M i H s → Entry_d M j A s → M.mem j i → M.MemberSubset A H)
    (fin : Finite_d pairs w p) (some : ∃ x, M.mem x p)
    (covered : ∀ x, M.mem x p → ∃ i, Appears_d M s x i) :
    ∃ i H, Entry_d M i H s ∧ M.MemberSubset p H := by
  let ρ := (Definable.nilEnv s).push s
  let φ : BinarySchema 1 := { code := closedₛ appears_m (.bound 2) (.bound 1) .newest }
  have read x i : φ.denote ρ x i ↔ Appears_d M s x i :=
    readₛ appears_sat_l M Z.1 ((ρ.push x).push i) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := p) (Y := γ) (by
    intro x hx
    obtain_dep ⟨i,H,ih,h⟩ := covered x hx
    exact ⟨i,(seq.2.2 i).mpr ⟨H,ih⟩,(read x i).mpr ⟨H,ih,h⟩⟩)
  obtain_dep ⟨B,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have pick i (hi : M.mem i B) : ∃ x, M.mem x p ∧ Entry_d M x i f := by
    obtain_dep ⟨x,xi⟩ := (ran i).mp hi
    exact ⟨x,fn.input_mem_of_pairMember xi,xi⟩
  obtain_dep ⟨n,hn,small⟩ := fin
  have finite : Finite_d pairs w B :=
    ⟨n,hn,small_range Z ((hw.isOrdinal kp).mem hn) small fn.1 fn.2.1 ran⟩
  obtain_dep ⟨y,hy⟩ := some
  obtain_dep ⟨k,yk⟩ := (fn.2.1 y).mp hy
  obtain_dep ⟨i,hi,greatest⟩ := ZF.finite_max_l pairs zf hw seq.1 finite (fun i h => by
    obtain_dep ⟨_,_,a⟩ := pick i h
    exact fn.output_mem_of_pairMember a) ⟨k,(ran k).mpr ⟨y,yk⟩⟩
  obtain_dep ⟨a,_,ai⟩ := pick i hi
  obtain_dep ⟨H,ih,_⟩ := (read a i).mp (law a i ai)
  refine ⟨i,H,ih,fun x hx => ?_⟩
  obtain_dep ⟨j,xj⟩ := (fn.2.1 x).mp hx
  obtain_dep ⟨A,ja,xa⟩ := (read x j).mp (law x j xj)
  rcases greatest j ((ran j).mpr ⟨x,xj⟩) with ji | rfl
  · exact mono i H j A ih ja ji x xa
  exact seq.2.1.2 _ _ _ ja ih ▸ xa

variable (M : Structure.{u}) in
set_predicate Upper_d / upper_m (E s H) in M :=
  ⟪H ∈ E ∧ ∀ i A, entry_sat_l(i,A,s) → A ⊆ H⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Stage_d / stage_m (E e s H) in M using I :=
  ⟪upper_sat_l(E,s,H) ∧ ∀ i x, Formula.satisfies_isSequenceOfLength_iff(s,i) →
    entry_sat_l(i,x,e) → (∃ A, upper_sat_l(E,s,A) ∧ x ∈ A) → x ∈ H⟫

/-- Finite character of the downward closure of E inside the power set
of D. This formulation allows E to require a fixed set of generators. -/
def Closed (I : kpair_convention_l.Interpretation M) (w D E : M.Domain) : Prop :=
  ∀ G, M.MemberSubset G D →
    (∀ p, M.MemberSubset p G → Finite_d I w p → ∃ H, M.mem H E ∧ M.MemberSubset p H) →
      ∃ U, M.mem U E ∧ M.MemberSubset G U

/-- An increasing union is approximated by its members from inside.
Retaining that inclusion allows witnesses in one stage to persist
at the union, in addition to checking finite restrictions. -/
def InnerClosed (I : kpair_convention_l.Interpretation M) (w D E : M.Domain) : Prop :=
  ∀ G, M.MemberSubset G D →
    (∀ p, M.MemberSubset p G → Finite_d I w p → (∃ x, M.mem x p) →
      ∃ H, M.mem H E ∧ M.MemberSubset p H ∧ M.MemberSubset H G) →
      ∃ U, M.mem U E ∧ M.MemberSubset G U

/-- The choice at a particular stage is made among all upper bounds
that contain the enumerated point, if such a bound exists. -/
theoremₛ maximal_of_limits (hw : M.IsOmega w) (sub : ∀ H, M.mem H E → M.MemberSubset H D)
    (close : InnerClosed pairs w D E) :
    ∃ U, M.mem U E ∧ ∀ V, M.mem V E → M.MemberSubset U V → M.MemberSubset V U := by
  obtain_dep ⟨α,e,ord,fn,onto⟩ := ZFC.ordinal_enum_l Z pairs D
  let ρ := ((Definable.nilEnv E).push E).push e
  let φ : BinarySchema 2 := { code := closedₛ stage_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read s H : φ.denote ρ s H ↔ Stage_d pairs E e s H :=
    readₛ stage_sat_l pairs Z.1 ((ρ.push s).push H) (.bound 3) (.bound 2) (.bound 1) .newest
  have upper {γ s} (hs : M.IsRecursiveSequence pairs (φ.denote ρ) s γ) :
      ∃ G, Upper_d M E s G := by
    have stage {i H} (ih : Entry_d M i H s) :
        ∃ t, M.IsRestrictionOf pairs t s i ∧ Upper_d M E t H := by
      obtain_dep ⟨t,cut,run⟩ := hs.2 i ((hs.1.2.2 i).mpr ⟨H,ih⟩) H ih
      exact ⟨t,cut,((read t H).mp run).1⟩
    have member {i H} (ih : Entry_d M i H s) : M.mem H E := by
      obtain_dep ⟨_,_,h⟩ := stage ih
      exact h.1
    obtainₛ G, law := ⟪x ∈ D | ∃ i, appears_sat_l(s,x,i)⟫
    suffices ∃ U, M.mem U E ∧ M.MemberSubset G U by
      obtain_dep ⟨U,u,gu⟩ := this
      exact ⟨U,u,fun i H ih x hx => gu x ((law x).mpr ⟨sub H (member ih) x hx,i,H,ih,hx⟩)⟩
    apply close G (fun x hx => ((law x).mp hx).1)
    intro p pg fin some
    obtain_dep ⟨i,H,ih,ph⟩ := capture Z hw hs.1 (fun i H j A ih ja ji => by
      obtain_dep ⟨t,cut,h⟩ := stage ih
      exact h.2 j A ((cut.2 j A).mpr ⟨ji,ja⟩)) fin some
      (fun x hx => ((law x).mp (pg x hx)).2)
    exact ⟨H,member ih,ph,fun y hy =>
      (law y).mpr ⟨sub H (member ih) y hy,i,H,ih,hy⟩⟩
  have step i s (hi : M.mem i α) (hs : M.IsRecursiveSequence pairs (φ.denote ρ) s i) :
      ∃ H, φ.denote ρ s H := by
    obtain_dep ⟨x,ix⟩ := (fn.2.1 i).mp hi
    have same j y (len : M.IsSequenceOfLength pairs s j) (jy : Entry_d M j y e) : y = x := by
      have eq : j = i := Z.1.eq_of_same_members _ _ (fun m =>
        (len.2.2 m).trans (hs.1.2.2 m).symm)
      exact fn.1.2 i y x (eq ▸ jy) ix
    by_cases add : ∃ A, Upper_d M E s A ∧ M.mem x A
    · obtain_dep ⟨H,h,hx⟩ := add
      exact ⟨H,(read s H).mpr ⟨h,fun j y len jy _ => (same j y len jy).symm ▸ hx⟩⟩
    obtain_dep ⟨H,h⟩ := upper hs
    exact ⟨H,(read s H).mpr ⟨h,fun j y len jy addY => (add ((same j y len jy) ▸ addY)).elim⟩⟩
  obtain_dep ⟨s,hs⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw ord φ ρ step
  obtain_dep ⟨U,hU⟩ := upper hs
  refine ⟨U,hU.1,fun V hv uv x hx => ?_⟩
  obtain_dep ⟨i,hi,ix⟩ := onto x (sub V hv x hx)
  obtain_dep ⟨H,ih⟩ := (hs.1.2.2 i).mp hi
  obtain_dep ⟨t,cut,run⟩ := hs.2 i hi H ih
  have good : Upper_d M E t V :=
    ⟨hv,fun j A ja y hy => uv y (hU.2 j A ((cut.2 j A).mp ja).2 y hy)⟩
  exact hU.2 i H ih x (((read t H).mp run).2 i x (hs.1.restriction hi cut) ix ⟨V,good,hx⟩)

theoremₛ maximal (hw : M.IsOmega w) (sub : ∀ H, M.mem H E → M.MemberSubset H D)
    (seed : ∃ H, M.mem H E) (close : Closed pairs w D E) :
    ∃ U, M.mem U E ∧ ∀ V, M.mem V E → M.MemberSubset U V → M.MemberSubset V U := by
  apply maximal_of_limits Z hw sub
  intro G gd loc
  apply close G gd
  intro p pg fin
  by_cases some : ∃ x, M.mem x p
  · obtain_dep ⟨H,h,ph,_⟩ := loc p pg fin some
    exact ⟨H,h,ph⟩
  obtain_dep ⟨H,h⟩ := seed
  exact ⟨H,h,fun x hx => (some ⟨x,hx⟩).elim⟩

end FiniteCharacter

end InfinitaryCombinatorics.CountableSupport
