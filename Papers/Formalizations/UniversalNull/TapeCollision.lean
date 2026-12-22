import Formalizations.UniversalNull.DeterminedBits

/-! The diagonal c = d is used for the exceptional all-ones key.
For c ≠ d the same estimate excludes equality of the two tapes. -/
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
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)

variable (M : Structure.{u}) in
set_predicate Collision_d / collision_m (w J c d m u) in M :=
  ⟪∀ i ∈ m, ∀ k l, bit_sat_l(J,c,i,w,k) → bit_sat_l(J,d,i,w,l) →
    (k ∈ u ↔ Formula.satisfies_extensionalEq_iff_eq(c,d) ∨ l ∈ u)⟫

include Z hw fe index in
theoremₛ collision_cost (py : pow P w) (hc : M.mem c E) (hd : M.mem d E) (hm : M.mem m w) :
    ∃ U, Clopen_d M w P U ∧ Tiny_d pairs w m U ∧
      ∀ u, M.mem u U ↔ M.mem u P ∧ Collision_d M w J c d m u := by
  obtainₛ U,cut := ⟪u ∈ P | collision_sat_l(w,J,c,d,m,u)⟫
  obtain_dep ⟨n,hn,bound⟩ := tracks_bound Z hw fe index hm
  have dec : Decided_d M P U n := by
    intro x hx y hy xy
    refine (cut y).mpr ⟨hy,?_⟩
    intro i hi k l ik il
    rw [← xy k (bound c hc i hi k ik),← xy l (bound d hd i hi l il)]
    exact ((cut x).mp hx).2 i hi k l ik il
  obtainₛ D,ran := ⟪k ∈ n | ∃ i ∈ m, bit_sat_l(J,c,i,w,k)⟫
  have sub : M.MemberSubset D n := fun _ h => ((ran _).mp h).1
  have mw := (hw.isOrdinal kp).transitive.memberSubset hm
  obtainₛ f,ff,read := ⟪i ∈ m ↦ k ∈ D | bit_sat_l(J,c,i,w,k)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨k,_,ik⟩ := index.1 c hc i (mw i hi)
    exact ⟨k,ik⟩
  case unique => exact fun i _ => index.2.1 c i
  case bound => exact fun i k hi ik => (ran k).mpr ⟨bound c hc i hi k ik,i,hi,ik⟩
  have count : card m D := ⟨f,ff,fun i j k ik jk =>
    (index.2.2.1 c i c j k ((read i k).mp ik).2 ((read j k).mp jk).2).2⟩
  refine ⟨U,⟨fun _ h => ((cut _).mp h).1,n,hn,dec⟩,
    determined_tiny Z hw py hn sub count dec ?_,cut⟩
  intro x y hx hy off k hk
  obtain_dep ⟨_,i,hi,ik⟩ := (ran k).mp hk
  obtain_dep ⟨l,_,il⟩ := index.1 d hd i (mw i hi)
  rw [((cut x).mp hx).2 i hi k l ik il,((cut y).mp hy).2 i hi k l ik il]
  by_cases eq : c = d
  · exact iff_of_true (.inl eq) (.inl eq)
  refine or_congr Iff.rfl (off l ?_)
  intro hl
  obtain_dep ⟨_,j,_,jl⟩ := (ran l).mp hl
  exact eq (index.2.2.1 c j d i l jl il).1

include Z hw fe index in
theoremₛ avoid_pair (random : Full_d pairs w P A T)
    (hc : M.mem c E) (hd : M.mem d E) (hs : M.mem s A) :
    ∃ m, M.mem m w ∧ ∃ v, M.mem v A ∧ ent v s T ∧
      ∀ u, M.mem u v → ¬ Collision_d M w J c d m u := by
  have power := random.2.1.1
  obtain ⟨ms,pos⟩ := (random.1 s).mp hs
  apply Classical.byContradiction
  intro none
  refine pos ⟨ms.1,?_⟩
  intro i hi
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 i hi
  obtain_dep ⟨U,cl,tiny,cut⟩ := collision_cost Z hw fe index power hc hd hm
  obtainₛ v,rest := ⟪u ∈ s | u ∉ U⟫
  have nul : Null_d pairs w P v := by
    apply Classical.byContradiction
    intro nz
    have hv := (random.1 v).mpr ⟨meas_diff Z hw power ms
      (meas_open Z hw power (open_of_clopen cl)) rest,nz⟩
    exact none ⟨m,hm,v,hv,(random.2.1.2.2.2.1 v hv s hs).mpr
      (fun _ h => ((rest _).mp h).1),fun u h bad => ((rest u).mp h).2
      ((cut u).mpr ⟨ms.1 u ((rest u).mp h).1,bad⟩)⟩
  obtain_dep ⟨V,op,lt,sub⟩ := nul.2 m hm
  obtain_dep ⟨W,ew,un⟩ := error_add Z hw power hm sm.predecessor_mem
    ⟨open_of_clopen cl,light Z P tiny⟩ ⟨op,lt⟩
  refine ⟨W,ew.1,ew.2,?_⟩
  intro u hu
  by_cases h : M.mem u U
  · exact (un u).mpr (.inl h)
  exact (un u).mpr (.inr (sub u ((rest u).mpr ⟨hu,h⟩)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
