import GuardrailRequests
import GuardrailDirected

/-! Simultaneous readings of persistent marks in a generic extension. -/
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
variable {K₀ : Structure.{u}} (zK : K₀.Models ZFC) (e₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ x, M.mem x a ∧ e₀ x = y)
    (O : order D V D) (gen : Generic_d M D V D Ω)
    {G₀ : K₀.Domain} (read : ∀ x, K₀.mem x G₀ ↔ ∃ p, Ω p ∧ e₀ p = x)

include Z zK inj full in
theoremₛ image_mark : Bounding.Mark_d K₀ (e₀ T) (e₀ y) (e₀ k) (e₀ p) ↔
    Bounding.Mark_d M T y k p := by
  obtain_dep ⟨a,key⟩ := (pairs).total y k
  have tag := image_kpair_l e₀ full key
  have edge := image_entry_iff_l e₀ inj full (KP.exists_pair kp) zK.1 a p T
  constructor
  · rintro ⟨u,tag',up⟩
    exact ⟨a,key,edge.mpr (kpair_unique_l K₀ zK.1 tag tag' ▸ up)⟩
  rintro ⟨u,key',up⟩
  exact ⟨e₀ u,image_kpair_l e₀ full key',(image_entry_iff_l e₀ inj full
    (KP.exists_pair kp) zK.1 _ _ _).mp up⟩

include Z zK inj full O gen read

/-- Simultaneous realization of internal finite families of
persistent statements which hold somewhere in the generic. -/
theoremₛ in_filter (nat : K₀.IsOmega (e₀ w)) (fa : fin w A)
    {n} (φ : BinarySchema n) (ρ : Env K₀ n) {R : M.Domain → M.Domain → Prop}
    (rel : ∀ y p, φ.denote ρ (e₀ y) (e₀ p) ↔ R y p)
    (down : ∀ p, M.mem p D → ∀ q, M.mem q D → ent q p V → ∀ y, R y p → R y q)
    (each : ∀ y, M.mem y A → ∃ p, Ω p ∧ R y p) :
    ∃ s, Ω s ∧ ∀ y, M.mem y A → R y s := by
  obtain_dep ⟨sub,⟨b,hb⟩,join⟩ := filter_directed Z zK e₀ inj full gen read
  have ord' := image_cond_order_l kp zK.1 e₀ inj full O
  have mem {x y} : K₀.mem (e₀ x) (e₀ y) ↔ M.mem x y := image_member_l e₀ inj full
  obtain_dep ⟨m,hm,f,hf⟩ := fa
  have small : Finite_d (pairing zK) (e₀ w) (e₀ A) :=
    ⟨e₀ m,mem.mpr hm,e₀ f,image_injection_l e₀ inj full hf⟩
  obtain_dep ⟨s,hs,ok⟩ := choose_lower zK nat ord' sub hb join small φ ρ (by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := (full A a).mp ha
    obtain_dep ⟨p,gp,test⟩ := each y hy
    exact ⟨e₀ p,(read _).mpr ⟨p,gp,rfl⟩,(rel y p).mpr test⟩)
  obtain_dep ⟨q,gq,rfl⟩ := (read s).mp hs
  refine ⟨q,gq,fun y hy => ?_⟩
  obtain_dep ⟨t,ht,test,qt⟩ := ok (e₀ y) (mem.mpr hy)
  obtain_dep ⟨p,gp,rfl⟩ := (read t).mp ht
  exact down p (gen.proper p gp).1 q (gen.proper q gq).1
    ((image_entry_iff_l e₀ inj full (KP.exists_pair kp) zK.1 q p V).mpr qt) y
    ((rel y p).mp test)

theoremₛ in_limits (nat : K₀.IsOmega (e₀ w)) (fa : fin w A)
    (down : Persistent_d M D V L) (each : ∀ y, M.mem y A → ∃ p, Ω p ∧ ent y p L) :
    ∃ s, Ω s ∧ ∀ y, M.mem y A → ent y s L := by
  let ρ := (Definable.nilEnv G₀).push (e₀ L)
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  apply in_filter Z zK e₀ inj full O gen read nat fa φ ρ _ down each
  intro y p
  have step : φ.denote ρ (e₀ y) (e₀ p) ↔ Entry_d K₀ (e₀ y) (e₀ p) (e₀ L) :=
    readₛ entry_sat_l K₀ zK.1 ((ρ.push (e₀ y)).push (e₀ p)) (.bound 1) .newest
      (.bound 2)
  exact step.trans (image_entry_iff_l e₀ inj full (KP.exists_pair kp) zK.1 y p L).symm

theoremₛ in_hits (nat : K₀.IsOmega (e₀ w)) (fa : fin w A)
    (down : Persistent_d M D V T)
    (each : ∀ y, M.mem y A → ∃ p, Ω p ∧ Bounding.Mark_d M T y k p) :
    ∃ s, Ω s ∧ ∀ y, M.mem y A → Bounding.Mark_d M T y k s := by
  let ρ := ((Definable.nilEnv G₀).push (e₀ T)).push (e₀ k)
  let φ : BinarySchema 2 := {
    code := closedₛ Bounding.mark_m (.bound 3) (.bound 1) (.bound 2) .newest }
  refine in_filter Z zK e₀ inj full O gen read nat fa φ ρ ?_ ?_ each
  · intro y p
    have step : φ.denote ρ (e₀ y) (e₀ p) ↔ Bounding.Mark_d K₀ (e₀ T) (e₀ y) (e₀ k) (e₀ p) :=
      readₛ Bounding.mark_sat_l K₀ zK.1 ((ρ.push (e₀ y)).push (e₀ p))
        (.bound 3) (.bound 1) (.bound 2) .newest
    exact step.trans (image_mark Z zK e₀ inj full)
  rintro p hp q hq qp y ⟨v,tag,vp⟩
  exact ⟨v,tag,down p hp q hq qp v vp⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
