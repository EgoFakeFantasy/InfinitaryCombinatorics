import Formalizations.UniversalNull.VoterPrice
import Formalizations.UniversalNull.QuotedName

/-! At a fixed precision, one generic reads both digits chosen by the
same voter. This gives the product estimate without a distributional
assumption on the voters. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M D V D)
variable (hw : M.IsOmega w) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (tab : Table_d M w A B T)
    (st : State_d pairs B S z U)
variable (real : QuotedReadings Z D V w B A R o L Q T)
variable (panel : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pos : Positive_d pairs w B z H F)

include onto ord hw reg st real in
theoremₛ voter_times (hy : M.mem y A) (hd : M.mem d A) (yy : ent Y y L)
    (q : Quote_d M Q Y d r) (hr : UnitReal_d pairs w r)
    (ys : Reading_d pairs w T U y s) (dt : Reading_d pairs w T U d t) (n : Mesh Z hw) :
    Near (digit ys.1 n * digit hr n) (digit dt.1 n * n) n := by
  let i := digit ys.1 n
  let j := digit dt.1 n
  obtain ⟨X,xu,u⟩ := (ys.2 _ n.mem _ i.mem).mp (digit_entry ys.1 n)
  obtain ⟨W,wu,v⟩ := (dt.2 _ n.mem _ j.mem).mp (digit_entry dt.1 n)
  obtain ⟨Ω,gen,h₁,h₂⟩ := two_hits Z enum onto ord reg st xu wu
  obtain ⟨nz,e,Γ,_,inj,full,_,law,read⟩ := real Ω gen
  have mem {a b} : (extension_l M zf D V D Ω).mem (e a) (e b) ↔ M.mem a b :=
    image_member_l e inj full
  obtain ⟨s',ps⟩ := law.1.1 _ (mem.mpr hy)
  obtain ⟨t',pt⟩ := law.1.1 _ (mem.mpr hd)
  have es := (read _ hy _ ps _ n.mem _ i.mem _ u).mp h₁
  have et := (read _ hd _ pt _ n.mem _ j.mem _ v).mp h₂
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  have ind := (law.1.2.1 _ (mem.mpr hy) _ ps).2.2 _ ((edge _ _ _).mp yy) _ _ es
  have price := law.2.2 _ _ _ _ (check_quote e inj full q) pt
  by_cases hit : ∃ p, (extension_l M zf D V D Ω).mem p Γ ∧ (extension_l M zf D V D Ω).mem p (e Y)
  · have eq : digit ys.1 n = n := Mesh.ext (inj (ind.1 hit))
    have ar := (edge _ _ _).mp (digit_entry hr n)
    have close : Near (digit hr n) (digit dt.1 n) 1 := by
      have bound {a b : Mesh Z hw} (h : ∀ l, (extension_l M zf D V D Ω).mem l (e a.val) →
          (extension_l M zf D V D Ω).mem l (e b.val) ∨ l = e b.val) : a ≤ b+1 := by
        apply inc Z
        intro k hk
        apply (Mesh.succ b k).mpr
        rcases h _ (mem.mpr hk) with m | same
        · exact .inl (mem.mp m)
        exact .inr (by rw [inj same]; exact fun _ => Iff.rfl)
      exact ⟨bound ((price.1 hit).1 _ _ _ ar et),bound ((price.1 hit).2 _ _ _ et ar)⟩
    rw [eq,mul_comm n]
    simpa only [one_mul] using close.scale n
  have zi : digit ys.1 n = 0 := mesh_zero Z (fun a ha => ind.2 hit _ (mem.mpr ha))
  have zj : digit dt.1 n = 0 := mesh_zero Z (fun a ha => price.2 hit _ _ et _ (mem.mpr ha))
  rw [zi,zj,zero_mul,zero_mul]
  exact (Near.refl _).weaken n.nonneg

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
