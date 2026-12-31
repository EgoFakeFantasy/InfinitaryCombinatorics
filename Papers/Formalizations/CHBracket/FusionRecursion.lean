import Formalizations.CHBracket.FusionLimit
import Formalizations.CHBracket.FusionSuccessor

/-!
# One internal sequence of coherent bounds

Recursion on the full domain, including the last row, uses the actual
formula for extension by a single coherent point.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}

namespace Grading
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

namespace Spine
namespace Road
variable {H₁ : Spine Δ G K}
variable (g₁ : H₁.Road i H)
include g₁

theorem step (hi : S.mem i P.δ) :
    ∃ r, H₁.At i r ∧ ∀ j x, Entry_d S j x H → S.IsRestrictionOf I x r j := by
  obtain ⟨B,R,c⟩ := P.row hi
  obtain ⟨D,V,f₀,v₀,_,t⟩ := row_iteration_step_l (ZFC.models_zf_l P.z) P.hw
    (proper_rule P.z P.hw P.X).1 P.it c.1 c.2
  rcases t with ⟨⟨j,sc⟩,_⟩ | lim
  · have jk := Blend.bound c _ sc.predecessor_mem
    have ik := oc_succ_in_lim_l (ZF.modelsKP (ZFC.models_zf_l P.z)) H₁.lim jk sc
    obtain ⟨X,Y,d⟩ := P.initial Δ.last jk
    obtain ⟨y,e⟩ := (g₁.dom j).mp sc.predecessor_mem
    obtain ⟨r,h,yr⟩ := H₁.advance ik sc d c (g₁.atRow _ _ e)
    refine ⟨r,h,?_⟩
    intro n x v
    rcases (sc _).mp ((g₁.dom _).mpr ⟨x,v⟩) with nj|nj
    · exact (g₁.runs _ _ _ _ nj v e).comp_l yr ((π.ord.mem jk).transitive.memberSubset nj)
    obtain rfl := P.z.1.eq_of_same_members _ _ nj
    exact (g₁.fn.2 _ _ _ e v) ▸ yr
  · exact g₁.limit c f₀ v₀ lim

end Road

variable (I₀ : kpair_convention_l.Interpretation S) in
set_predicate Extend_d / extendFusion_m (k w B R L E N G D F K H r) in S using I₀ :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,H) ∧ pointRows_sat_l(k,w,B,R,L,E,N,G,D,F,K,i,r) ∧
    (∀ j x, entry_sat_l(j,x,H) → Formula.satisfies_isRestriction_iff(x,r,j))⟫

variable (H₁ : Spine Δ G K)
include H₁

theorem build : ∃ H, H₁.Road P.δ H := by
  let ρ := (((((((((((Definable.nilEnv π.k).push π.k).push P.ω).push π.B).push π.R).push π.L).push E).push N).push G).push P.F).push F).push K
  let φ : BinarySchema 11 := {
    code := closedₛ extendFusion_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read H r : φ.denote ρ H r ↔ Extend_d I π.k P.ω π.B π.R π.L E N G P.F F K H r :=
    readₛ extendFusion_sat_l I P.z.1 ((ρ.push H).push r) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨H,h,l,t⟩ := Characteristics.Towers.build P.z P.hw P.it.1.conditions.1 H₁.At
    (fun j _ x y => S.IsRestrictionOf I x y j) φ ρ read
    (fun _ _ hi f u v => Road.step (H₁ := H₁) ⟨f.1,f.2,u,v⟩ hi)
  exact ⟨H,h.1,h.2,l,t⟩

theorem fuse : ∃ a, π.Has a ∧ H₁.grading.Fuses G a := by
  obtain ⟨H,h⟩ := H₁.build
  obtain ⟨r,e⟩ := (h.dom _).mp P.next.predecessor_mem
  obtain ⟨_,a,_,_,_,ca,l⟩ := h.atRow _ _ e
  have ha := (Δ.code.bounds ca).2
  refine ⟨a,ha,?_⟩
  intro n hn p hp np
  obtain ⟨x,_,px,ax,_⟩ := l _ hn _ hp np
  obtain rfl := π.unique px (π.self (π.total hp))
  refine ⟨ax,?_⟩
  intro i ei m hm u
  obtain ⟨j,jk,sc,_⟩ := H₁.grading.next ei
  obtain ⟨s,t⟩ := (h.dom _).mp (P.it.1.conditions.1.transitive _
    P.next.predecessor_mem _ jk)
  obtain ⟨_,b,_,_,_,cb,z⟩ := h.atRow _ _ t
  obtain ⟨x,hx,px,_,keep⟩ := z _ hn _ hp np
  obtain ⟨X,Y,d⟩ := P.initial Δ.last jk
  have ab := Δ.cut_at d (h.has d t) cb ca (h.runs _ _ _ _ jk t e)
  have ss := (next_index P.z.1 (π.ord.mem jk)).mpr sc
  exact ⟨j,jk,ss,x,hx,b,ab.1.1,px,ab,keep _ ei ss _ hm u⟩

end Spine

theorem fusion (A₀ : Grading π P F E M N) (count : CountableModels.SetForcing.Enumerated S)
    (lim : S.IsLimitOrdinal π.k) (wk : S.mem P.ω π.k) :
    Fusion_d (S := S) π.k P.ω π.B π.R π.L E N := by
  intro G s h
  obtain ⟨K,sm,u⟩ := union_changes P.z P.hw (A₀.counted wk) s
  have b : A₀.Spine G K := ⟨count,lim,wk,fn0_function_l (ZF.modelsKP (ZFC.models_zf_l P.z)) s,
    h,sm,u⟩
  exact b.fuse

end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
