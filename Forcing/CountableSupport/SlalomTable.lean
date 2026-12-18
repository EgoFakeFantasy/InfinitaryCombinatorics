import SlalomPrefix
import BoundPrediction

/-! Restrict the existing name tables to arbitrary ground finite alphabets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {a u v X A Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

/-- All marked answers are legitimate letters. This requirement also
applies off the chosen generic. -/
def Valid (M : Structure.{u}) (a H : M.Domain) : Prop :=
  ∀ p i x, Mark_d M H i x p → ∀ m, Entry_d M i m a → M.mem x m

section
variable (M : Structure.{u})

private set_predicate Clip_d / clip_m (a J c p) in M :=
  ⟪∃ i x m y, kpair_sat_l(c,i,x) ∧ entry_sat_l(i,m,a) ∧ x ∈ m ∧
    Bounding.mark_sat_l(J,i,y,p) ∧ (y ∈ m → Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

set_predicate Capped_d / capped_m (H i q g) in M :=
  ⟪∃ x, entry_sat_l(i,x,g) ∧ Bounding.mark_sat_l(H,i,x,q)⟫

set_predicate Hit_d / hit_m (H k q g) in M :=
  ⟪∀ i ∈ k, Capped_d(H,i,q,g)⟫

set_predicate Controls_d / controls_m (ω D V H g q) in M :=
  ⟪∀ i ∈ ω, ∀ r ∈ D, entry_sat_l(r,q,V) →
    ∃ t ∈ D, entry_sat_l(t,r,V) ∧ Capped_d(H,i,t,g)⟫

set_predicate Controlled_d / controlled_m (ω W D V H q) in M :=
  ⟪∃ g ∈ W, Controls_d(ω,D,V,H,g,q)⟫
end

def Captures (M : Structure.{u}) (ω a W D V : M.Domain) : Prop :=
  ∀ H, Table M ω D V H → Valid M a H → ∀ p, M.mem p D →
    ∃ q, M.mem q D ∧ Entry_d M q p V ∧ Controlled_d M ω W D V H q

/-- Replace an out-of-alphabet answer by all allowed answers. In every
extension where the original name is bounded, the replacements cannot
occur on the generic. -/
theoremₛ clip {J} (hw : M.IsOmega ω) (pos : Positive_d pairs ω a) (T : Table M ω D V J) :
    ∃ H, Table M ω D V H ∧ Valid M a H ∧ ∀ p i x, Mark_d M H i x p →
      ∃ y, Mark_d M J i y p ∧ ∀ m, Entry_d M i m a → M.mem y m → x = y := by
  obtainₛ P,prod := ⟪ω × ω⟫ using pairs
  let ρ := ((Definable.nilEnv ω).push a).push J
  let φ : BinarySchema 2 := {
    code := closedₛ clip_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel c p : φ.denote ρ c p ↔ Clip_d M a J c p :=
    readₛ clip_sat_l M Z.1 ((ρ.push c).push p)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H,_,graph⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ D P
  have law c p : Entry_d M c p H ↔ M.mem c P ∧ M.mem p D ∧ Clip_d M a J c p :=
    (graph c p).trans (and_congr Iff.rfl (and_congr Iff.rfl (rel c p)))
  have read p i x (hit : Mark_d M H i x p) : ∃ m y, Entry_d M i m a ∧ M.mem x m ∧
      Mark_d M J i y p ∧ (M.mem y m → x = y) := by
    obtain_dep ⟨c,ix,cp⟩ := hit
    obtain_dep ⟨s,t,m,y,st,sm,tm,sy,h⟩ := ((law c p).mp cp).2.2
    obtain ⟨rfl,rfl⟩ := pairs.injective ix st
    exact ⟨m,y,sm,tm,sy,h⟩
  refine ⟨H,⟨T.refl,T.trans,?_,?_⟩,?_,?_⟩
  · rintro p q hp hq qp i x ⟨c,ix,cp⟩
    obtain_dep ⟨hc,_,s,t,m,y,st,sm,tm,sy,h⟩ := (law c p).mp cp
    exact ⟨c,ix,(law c q).mpr ⟨hc,hq,s,t,m,y,st,sm,tm,T.down p q hp hq qp s y sy,h⟩⟩
  · intro p hp i hi
    obtain_dep ⟨q,hq,qp,y,_,iy⟩ := T.total p hp i hi
    obtain_dep ⟨m,hm,im⟩ := pos.1.2.2 i hi
    have pick : ∃ x, M.mem x m ∧ (M.mem y m → x = y) := by
      by_cases h : M.mem y m
      · exact ⟨y,h,fun _ => rfl⟩
      obtain_dep ⟨x,hx⟩ := pos.2 i m im
      exact ⟨x,hx,fun hy => (h hy).elim⟩
    obtain_dep ⟨x,hx,h⟩ := pick
    have xw := (hw.isOrdinal kp).transitive m hm x hx
    obtain_dep ⟨c,ix⟩ := pairs.total i x
    exact ⟨q,hq,qp,x,xw,c,ix,(law c q).mpr
      ⟨(prod c).mpr ⟨i,hi,x,xw,ix⟩,hq,i,x,m,y,ix,im,hx,iy,h⟩⟩
  · intro p i x hit m im
    obtain_dep ⟨k,_,ik,hx,_⟩ := read p i x hit
    exact pos.1.1.2 i k m ik im ▸ hx
  intro p i x hit
  obtain_dep ⟨k,y,ik,_,iy,h⟩ := read p i x hit
  exact ⟨y,iy,fun m im => pos.1.1.2 i k m ik im ▸ h⟩

theorem hit_down (T : Table M ω D V H) (hp : M.mem p D) (hq : M.mem q D)
    (qp : Entry_d M q p V) (hit : Hit_d M H k p g) : Hit_d M H k q g := by
  intro i hi
  obtain_dep ⟨x,ix,m⟩ := hit i hi
  exact ⟨x,ix,T.down p q hp hq qp i x m⟩

theorem hit_sub (sub : M.MemberSubset g h) (hit : Hit_d M H k p g) : Hit_d M H k p h := by
  intro i hi
  obtain_dep ⟨x,⟨c,ix,hc⟩,m⟩ := hit i hi
  exact ⟨x,⟨c,ix,sub c hc⟩,m⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
