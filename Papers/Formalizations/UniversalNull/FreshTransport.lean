import Formalizations.UniversalNull.ExtendedCylinder
import Formalizations.UniversalNull.PrefixSwaps

/-! Send one specified cylinder onto a given cylinder and move all
remaining points of the original finite block to fresh keys. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (space : prod X w P)
    (fam : Family_d pairs w P X F)
include hw py space fam

theoremₛ fresh_transport (hN : M.mem N w) (kn : M.mem k N) (ln : M.mem l N)
    (hi : M.mem i w) (hj : M.mem j w) (a b : M.Domain) :
    ∃ f, M.mem f F ∧ Carries_d pairs w P f k i a l j b ∧
      ∀ t, M.mem t N → ∀ x, M.mem x P → (t = k → ¬ Agree_d M i a x) →
        ∃ u, M.mem u w ∧ ¬ M.mem u N ∧ Point_d M f t x u x := by
  obtain_dep ⟨σ,sw,away⟩ := fresh_swap Z hw hN
  obtain_dep ⟨n,g,hn,gp,graph⟩ := whole_keys Z hw py space sw
  have nw := (hw.isOrdinal kp).transitive N hN
  obtain_dep ⟨v,hv,kv⟩ := sw.1.2.2 k (nw k kn)
  have ne : v ≠ l := fun eq => away k kn v kv (eq.symm ▸ ln)
  obtain_dep ⟨h,hh,send,idle⟩ := isolated_exchange Z hw py space fam hv (nw l ln) ne hi hj a b
  obtain_dep ⟨m,hm,hp⟩ := (fam h).mp hh
  obtain_dep ⟨d,hd,f,fp,comp⟩ := compose_pieces Z hw py space hn hm gp hp
  refine ⟨f,(fam f).mpr ⟨d,hd,fp⟩,?_,?_⟩
  · intro x hx y hy xy
    obtain_dep ⟨s,_,u,_,xu⟩ := point_at Z space gp (nw k kn) hx
    obtain ⟨ks,rfl⟩ := graph k x s u xu
    have eq := sw.1.1.2 k s v ks kv
    subst s
    exact (comp k _ l y).mpr ⟨v,_,xu,send _ y hx hy xy⟩
  intro t ht x hx outside
  obtain_dep ⟨u,hu,y,_,xy⟩ := point_at Z space gp (nw t ht) hx
  obtain ⟨tu,eq⟩ := graph t x u y xy
  subst y
  have fresh := away t ht u tu
  have ul : u ≠ l := fun eq => fresh (eq.symm ▸ ln)
  have diff : u = v → ¬ Agree_d M i a x := by
    intro eq
    subst u
    exact outside (sw.1.1.2 v t k (sw.2.1 t v tu) (sw.2.1 k v kv))
  exact ⟨u,hu,fresh,(comp t x u x).mpr ⟨u,x,xy,idle u x hu hx ul diff⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
