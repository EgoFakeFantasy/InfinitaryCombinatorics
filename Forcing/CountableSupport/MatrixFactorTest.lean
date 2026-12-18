import MatrixRelative
import YesMetaZFC.Model.Forcing.Boolean.QuotientProjection

/-! A first-order test of relative completeness in the upper prefix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

section
variable (M : Structure.{u})

/-- A test in the upper extension. Absolute parts are checked on
the actual image of the smaller factor. Y will range over names
from the *lower* prefix, not arbitrary names of the upper one. -/
set_predicate Probe_d / probe_m (A T P S Y) in M :=
  ⟪A ⊆ P ∧
    (∀ p ∈ A, ∀ q ∈ A, entry_sat_l(p,q,S) ↔ entry_sat_l(p,q,T)) ∧
    (∀ p ∈ A, ∀ q ∈ A, cmp_sat_l(P,S,P,p,q) → cmp_sat_l(A,T,A,p,q)) ∧
    (dense_set_sat_l(A,T,A,Y) → Predense_d(P,S,Y))⟫

noncomputable def probe : UnarySchema 4 :=
  { code := closedₛ probe_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

variable (ψ : UnarySchema 4) in
set_predicate RelTest_d / relTest_m (B D V A T P S) in M using ψ :=
  ⟪∀ Y, name_sat_l(B,Y) → force_all_anchor_sat_l[⟨ψ.code.erase,ψ.code.closed⟩] (rowₛ[Y,S,P,T,A],D,V,D)⟫
end

abbrev Extends_d (M : Structure.{u}) := RelTest_d M probe

noncomputable def probeEnv (A T P S Y d : M.Domain) : Env M 5 :=
  ⟨Surface.sp_cons Y (Surface.sp_cons S (Surface.sp_cons P
    (Surface.sp_cons T (Surface.sp_cons A Fin.elim0)))),fun _ => d⟩

theoremₛ read_probe (L : order D V D) (gen : Generic_d M D V D Ω)
    (ext : Extends_d M B D V A T P S) (name : Name_d M B Y)
    {a t p s y : (large).Domain} (va : Qval_d M D V D Ω A a) (vt : Qval_d M D V D Ω T t)
    (vp : Qval_d M D V D Ω P p) (vs : Qval_d M D V D Ω S s) (vy : Qval_d M D V D Ω Y y) :
    Probe_d (large) a t p s y := by
  obtain_dep ⟨q,gq⟩ := gen.inhabited
  have law : Forces_d M D V D probe.code.erase (probeEnv A T P S Y D) q :=
    ext Y name q (gen.proper q gq).1 (gen.proper q gq).2
  let ξ := probeEnv (M := large) a t p s y a
  have sat := (forcing_closed_truth_l zf L gen probe.code.erase probe.code.closed (probeEnv A T P S Y D) ξ
    (Fin.cases vy (Fin.cases vs (Fin.cases vp (Fin.cases vt (Fin.cases va (fun i => Fin.elim0 i))))))).mp ⟨q,gq,law⟩
  exact (probe_sat_l (large) (preserves_zfc_l L Z gen).1 ξ
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp sat

include Z in
/-- Density of an old set is absolute for the *image of the old
order*. No such assertion is made about the larger order. -/
theoremₛ image_dense {L : Structure.{u}} (z : L.Models ZFC) (ι : M.Domain → L.Domain)
    (inj : Function.Injective ι) (full : ∀ a y, L.mem y (ι a) ↔ ∃ p, M.mem p a ∧ ι p = y)
    (h : Dense_set_d M A T A Y) : Dense_set_d L (ι A) (ι T) (ι A) (ι Y) := by
  have mem {x y} : L.mem (ι x) (ι y) ↔ M.mem x y := image_member_l ι inj full
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (full Y y).mp hy
    exact ⟨mem.mpr (h.1 x hx).1,fun eq => (h.1 x hx).2 (inj eq)⟩
  intro y hy _
  obtain ⟨x,hx,rfl⟩ := (full A y).mp hy
  obtain_dep ⟨p,px,hp⟩ := h.2 x hx (nz Z hx)
  exact ⟨ι p,⟨mem.mpr px.1,fun eq => px.2.1 (inj eq),
    (image_entry_iff_l ι inj full (KP.exists_pair kp) z.1 p x T).mp px.2.2⟩,mem.mpr hp⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
