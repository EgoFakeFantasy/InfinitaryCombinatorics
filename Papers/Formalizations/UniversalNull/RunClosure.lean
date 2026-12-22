import Formalizations.UniversalNull.RunTree
import Formalizations.UniversalNull.IndexPlay

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open YesMetaZFC.SetTheory.Combinatorics
variable {θ θ₀ θ₁ Δ : M.Domain}
variable (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)
variable (nodes : ∀ s, M.mem s T ↔ LegalRun_d pairs k X L s ∧ ∃ x, LastMove_d M s x)
    (rel : ∀ t s, ent t s V ↔ M.mem t T ∧ M.mem s T ∧ M.MemberSubset s t)
    (law : ∀ s i, ent s i F ↔ M.mem s T ∧ ∃ x, LastMove_d M s x ∧ ent x i R)

include reg ak nodes rel in
theoremₛ run_tree_closed (hu : M.mem u T)
    (limit : ∀ θ s, M.mem θ k → M.IsLimitOrdinal θ → fn s θ X → LegalRun_d pairs k X L s →
      ∃ x, M.mem x X ∧ ent s x L) :
    TowerClosed_d pairs a T V u := by
  intro i f oi sub ff above down
  by_cases hit : ∃ j, M.mem j i
  · obtainₛ C,ran := ⟪ranₛ(f)⟫ via ff.1, ff.2.1
    have ct s (hs : M.mem s C) : M.mem s T := by
      obtain_dep ⟨j,js⟩ := (ran s).mp hs
      exact ff.output_mem_of_pairMember js
    have line : Tr_chain_d (M := M) C := by
      intro s hs t ht
      obtain_dep ⟨j,js⟩ := (ran s).mp hs
      obtain_dep ⟨l,lt⟩ := (ran t).mp ht
      rcases oi.compare_eq_l Z.1 (ff.input_mem_of_pairMember js)
          (ff.input_mem_of_pairMember lt) with rfl | jl | lj
      · obtain rfl := ff.1.2 _ _ _ js lt
        exact .inl (fun _ h => h)
      · exact .inl (((rel _ _).mp (down _ _ _ _ jl js lt)).2.2)
      exact .inr (((rel _ _).mp (down _ _ _ _ lj lt js)).2.2)
    have small := CantorMass.trans Z (family_size Z ff ran) (CantorMass.inc Z sub)
    obtain_dep ⟨U,un,r⟩ := run_union Z reg ak small line (fun s hs => ((nodes s).mp (ct s hs)).1)
    have over j s (js : ent j s f) : M.MemberSubset s U :=
      fun p hp => (un p).mpr ⟨s,(ran s).mpr ⟨j,js⟩,hp⟩
    obtain_dep ⟨j,hj⟩ := hit
    obtain_dep ⟨s,hs,js⟩ := ff.2.2 _ hj
    have cover : ∃ t, M.mem t T ∧ M.MemberSubset U t := by
      by_cases last : ∃ x, LastMove_d M U x
      · exact ⟨U,(nodes _).mpr ⟨r,last⟩,fun _ h => h⟩
      have valid := r
      obtain_dep ⟨θ,hθ,fu⟩ := r.1
      have lim : M.IsLimitOrdinal θ := by
        obtain_dep ⟨x,m,mx,_⟩ := ((nodes _).mp hs).2
        refine ⟨reg.1.1.mem hθ,⟨m,fu.input_mem_of_pairMember (run_inclusion (over _ _ js) mx)⟩,?_⟩
        intro l hl
        obtain_dep ⟨y,_,ly⟩ := fu.2.2 _ hl
        exact Classical.byContradiction fun no =>
          last ⟨y,l,ly,fun n z nz ln => no ⟨n,fu.input_mem_of_pairMember nz,ln⟩⟩
      obtain_dep ⟨x,hx,ux⟩ := limit _ _ hθ lim fu valid
      obtain_dep ⟨t,rt,en,ut⟩ := run_append Z reg valid hx ux
      exact ⟨t,(nodes _).mpr ⟨rt,x,en⟩,ut⟩
    obtain_dep ⟨t,ht,ut⟩ := cover
    refine ⟨t,ht,(rel _ _).mpr ⟨ht,hu,?_⟩,fun l n ln => (rel _ _).mpr
      ⟨ht,ff.output_mem_of_pairMember ln,fun p hp => ut p (over l n ln p hp)⟩⟩
    exact fun p hp => ut p (over _ _ js p (((rel _ _).mp (above _ _ js)).2.2 p hp))
  exact ⟨u,hu,(rel _ _).mpr ⟨hu,hu,fun _ h => h⟩,
    fun j n jn => (hit ⟨j,ff.input_mem_of_pairMember jn⟩).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
