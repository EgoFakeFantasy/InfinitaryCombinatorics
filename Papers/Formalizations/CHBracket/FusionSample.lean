import Formalizations.CHBracket.FusionSpine

/-!
# Simultaneous representatives at a successor stage

Uniformize the relation between sequence indices and raw representatives.
A bound in the previous row now satisfies the hypotheses for reading names
over that row.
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
variable (H₁ : Spine Δ G K)
include H₁

set_predicate Shows_d / showsRows_m (k B R L F G j n r) in S :=
  ⟪∀ p ∈ B, rd_entry0_sat_l(n,p,G) → ∃ x ∈ B, rd_entry0_sat_l(r,x,F) ∧
    restrict_sat_l(k,B,R,L,j,p,x)⟫

structure Sampling (_h : Spine Δ G K) (j X H : S.Domain) : Prop where
  fn : S.IsSetFunctionFromTo (pairing P.z) H P.ω X
  reads : ∀ n r, Entry_d S n r H → Shows_d (S := S) π.k π.B π.R π.L F G j n r

theorem sample (jk : S.mem j π.k) (d : P.Row j X Y) :
    ∃ H, H₁.Sampling j X H := by
  let ρ := (((((((Definable.nilEnv π.k).push π.k).push π.B).push π.R).push π.L).push F).push G).push j
  let φ : BinarySchema 7 := {
    code := closedₛ showsRows_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read n r : φ.denote ρ n r ↔ Shows_d (S := S) π.k π.B π.R π.L F G j n r :=
    readₛ showsRows_sat_l P.z.1 ((ρ.push n).push r) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨H,fn,g⟩ := ZFC.uniformize_formula_l I P.z φ ρ (X := P.ω) (Y := X) (by
    intro n hn
    obtain ⟨p,hp,v⟩ := H₁.fn.2.2 _ hn
    obtain ⟨x,px⟩ := π.cut (.inr jk) hp
    have ne : j ≠ π.k := fun eq =>
      KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) π.k (eq ▸ jk)
    obtain ⟨a,ha,ca⟩ := P.from_level Δ.code d (px.1.2.resolve_left ne)
    refine ⟨a,ha,(read _ _).mpr ?_⟩
    intro q _ v'
    obtain rfl := H₁.fn.1.2 _ _ _ v v'
    exact ⟨x,px.1.1,ca,px⟩)
  exact ⟨H,fn,fun n r e => (read _ _).mp (g n r e)⟩

omit H₁
namespace Sampling
variable {H₁ : Spine Δ G K} (h : H₁.Sampling j X H)
include h

theorem read (e : Entry_d S n r H) :
    ∃ p x, Entry_d S n p G ∧ Entry_d S r x F ∧ π.Cut j p x := by
  obtain ⟨p,hp,v⟩ := H₁.fn.2.2 _ (h.fn.input_mem_of_pairMember e)
  obtain ⟨x,_,cx,px⟩ := h.reads _ _ e p hp v
  exact ⟨p,x,v,cx,px⟩

theorem lookup (e : Entry_d S n p G) :
    ∃ r x, Entry_d S n r H ∧ Entry_d S r x F ∧ π.Cut j p x := by
  obtain ⟨r,_,v⟩ := h.fn.2.2 _ (H₁.fn.input_mem_of_pairMember e)
  obtain ⟨x,_,cx,px⟩ := h.reads _ _ v p (H₁.fn.output_mem_of_pairMember e) e
  exact ⟨r,x,v,cx,px⟩

theorem below (jk : S.mem j π.k) (sc : S.SuccessorOf j i)
    (b₀ : P.Row i B R) (d : P.Row j X Y) (tr : Transition S i B R X Y)
    (hy : S.mem y B) (cy : Entry_d S y b F) (l : H₁.BoundAt i b) :
    tr.BelowRows P.ω H y := by
  refine ⟨h.fn,?_,hy,?_⟩
  · intro n m a r nm e v
    obtain ⟨p,x,np,cx,px⟩ := h.read e
    obtain ⟨q,z,mq,cz,qz⟩ := h.read v
    have hp := H₁.fn.output_mem_of_pairMember np
    have hq := H₁.fn.output_mem_of_pairMember mq
    have le := H₁.stable.1 _ (h.fn.input_mem_of_pairMember e) _
      (h.fn.input_mem_of_pairMember v) nm _ hp _ hq np mq
    exact (Δ.read_order d (h.fn.output_mem_of_pairMember v)
      (h.fn.output_mem_of_pairMember e) cz cx).mp (π.mono hq hp le qz px)
  intro n r t s' e f'
  obtain ⟨p,x,np,cx,px⟩ := h.read e
  have hp := H₁.fn.output_mem_of_pairMember np
  obtain ⟨a,_,ca⟩ := Δ.name b₀ f'.pre
  have pa := π.compose (.inr jk) (.inr sc.predecessor_mem) hp px
    (Δ.cut_at b₀ f'.pre ca cx f'.cut)
  obtain ⟨u,_,pu,bu,_⟩ := l _ (h.fn.input_mem_of_pairMember e) _ hp np
  obtain rfl := π.unique pa pu
  exact (Δ.read_order b₀ hy f'.pre cy ca).mp bu

end Sampling
end Spine
end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
