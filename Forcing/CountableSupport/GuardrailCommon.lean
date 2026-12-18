import GuardrailGeneric

/-! Synchronize an old finite family with one more ultrafilter-large constraint. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
variable (M : Structure.{u}) in
private set_predicate HitRow_d / hitRow_m (T G y E) in M :=
  ⟪∀ k ∈ E, ∃ q ∈ G, Bounding.mark_sat_l(T,y,k,q)⟫

/-- Keep an additional large set B available for the constraint
at the next coordinate. This step also works for A empty. -/
theoremₛ synchronize (hw : M.IsOmega w) (charged : Charged_d pairs w X L T G U)
    (ax : M.MemberSubset A X) (fa : fin w A)
    (active : ∀ y, M.mem y A → ∃ p, M.mem p G ∧ ent y p L) (hb : M.mem B U)
    (hn : M.mem n w) :
    ∃ k, M.mem k w ∧ M.mem n k ∧ M.mem k B ∧
      ∀ y, M.mem y A → ∃ q, M.mem q G ∧ Bounding.Mark_d M T y k q := by
  obtain ⟨free,keep⟩ := (charged_iff Z).mp charged
  let ρ := ((Definable.nilEnv w).push T).push G
  let φ : BinarySchema 2 := {
    code := closedₛ hitRow_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel y E : φ.denote ρ y E ↔ HitRow_d M T G y E :=
    readₛ hitRow_sat_l M Z.1 ((ρ.push y).push E)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H,hh,meet⟩ := common_set Z hw free fa φ ρ (by
    intro y hy
    obtain_dep ⟨E,he,hit⟩ := keep y (ax y hy) (active y hy)
    exact ⟨E,he,(rel y E).mpr hit⟩)
  obtain_dep ⟨J,hj,jb,jh⟩ := free.ultra.1.2.2.2 B H hb hh
  obtain_dep ⟨k,hk,nk,kj⟩ := late Z hw free hj hn
  refine ⟨k,hk,nk,jb k kj,fun y hy => ?_⟩
  obtain_dep ⟨E,test,ke⟩ := meet k (jh k kj) y hy
  exact (rel y E).mp test k ke

variable {K₀ : Structure.{u}} (zK : K₀.Models ZFC) (e₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ x, M.mem x a ∧ e₀ x = y)
    (O : order D V D) (gen : Generic_d M D V D Ω)
    {G₀ : K₀.Domain} (read : ∀ x, K₀.mem x G₀ ↔ ∃ p, Ω p ∧ e₀ p = x)

include inj full O gen read in
theoremₛ synchronize_at (nat : K₀.IsOmega (e₀ w))
    {U₀ B₀ : K₀.Domain}
    (charged : Charged_d (pairing zK) (e₀ w) (e₀ X) (e₀ L) (e₀ T) G₀ U₀)
    (ax : M.MemberSubset A X) (fa : fin w A) (down : Persistent_d M D V T)
    (gp : Ω p) (active : ∀ y, M.mem y A → ent y p L) (hb : K₀.mem B₀ U₀)
    (hn : M.mem n w) :
    ∃ k, M.mem k w ∧ M.mem n k ∧ K₀.mem (e₀ k) B₀ ∧
      ∃ s, Ω s ∧ ent s p V ∧ ∀ y, M.mem y A → Bounding.Mark_d M T y k s := by
  have mem {x y} : K₀.mem (e₀ x) (e₀ y) ↔ M.mem x y := image_member_l e₀ inj full
  have sub : K₀.MemberSubset (e₀ A) (e₀ X) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (full A y).mp hy
    exact mem.mpr (ax i hi)
  obtain_dep ⟨m,hm,f,hf⟩ := fa
  have small : Finite_d (pairing zK) (e₀ w) (e₀ A) :=
    ⟨e₀ m,mem.mpr hm,e₀ f,image_injection_l e₀ inj full hf⟩
  obtain_dep ⟨l,hl,nl,lb,all⟩ := synchronize zK nat charged sub small (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (full A y).mp hy
    exact ⟨e₀ p,(read _).mpr ⟨p,gp,rfl⟩,
      (image_entry_iff_l e₀ inj full (KP.exists_pair kp) zK.1 _ _ _).mp (active i hi)⟩)
    hb (mem.mpr hn)
  obtain ⟨k,hk,rfl⟩ := (full w l).mp hl
  obtain_dep ⟨r,gr,hit⟩ := hits_together Z zK e₀ inj full O gen read nat
    ⟨m,hm,f,hf⟩ down (k := k) (fun y hy => all _ (mem.mpr hy))
  obtain_dep ⟨s,gs,sp,sr⟩ := gen.directed p r gp gr
  refine ⟨k,hk,mem.mp nl,lb,s,gs,sp,fun y hy => ?_⟩
  obtain_dep ⟨v,tag,vr⟩ := hit y hy
  exact ⟨v,tag,down r (gen.proper r gr).1 s (gen.proper s gs).1 sr v vr⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
