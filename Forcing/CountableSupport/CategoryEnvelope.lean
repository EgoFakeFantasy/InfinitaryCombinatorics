import SplittingUpper

/-! Internal bounds on states reached by a predicted sequence of moves. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

variable (M : Structure.{u}) in
set_predicate Grow_d / grow_m (f g n x y) in M :=
  ⟪∀ k ∈ x, ∀ j, (entry_sat_l(k,j,f) ∨ entry_sat_l(k,j,g)) → j ∈ y⟫

/-- Uniform bounds for the states reachable by the fallback map f or
any move at most g. Only a finite initial piece of each guide needs to
be encoded at any one trial. -/
structure Envelope (I : kpair_convention_l.Interpretation M) (w f g K : M.Domain) : Prop where
  fn : M.IsSetFunctionFromTo I K w w
  init : ∀ o, (∀ x, ¬ M.mem x o) → ∀ x, Entry_d M o x K → M.mem o x
  step : ∀ n m x y, M.SuccessorOf m n → Entry_d M n x K → Entry_d M m y K →
    Grow_d M f g n x y

theoremₛ envelope (hw : M.IsOmega w) (ff : M.IsSetFunctionFromTo pairs f w w)
    (fg : M.IsSetFunctionFromTo pairs g w w) : ∃ K, Envelope pairs w f g K := by
  let ρ := ((Definable.nilEnv w).push f).push g
  let φ : UnarySchema (2+2) := {
    code := closedₛ grow_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n x y : φ.denote ((ρ.push n).push x) y ↔ Grow_d M f g n x y :=
    readₛ grow_sat_l M Z.1 (((ρ.push n).push x).push y)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨a,sa,ha⟩ := hw.1.2 o ho
  obtain_dep ⟨K,fn,init,step⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw ha (by
    intro n x _ hx
    obtain_dep ⟨r,hr,first⟩ := ZF.omega_prefix_bound_l zf hw ff hx
    obtain_dep ⟨s,hs,second⟩ := ZF.omega_prefix_bound_l zf hw fg hx
    obtain_dep ⟨y,hy,ry,sy⟩ := above_two Z hw hr hs
    have tr := ((hw.isOrdinal kp).mem hy).transitive
    exact ⟨y,hy,(rel n x y).mpr fun k hk j h =>
      h.elim (fun kj => tr r ry j (first k j (.inl hk) kj))
        (fun kj => tr s sy j (second k j (.inl hk) kj))⟩)
  refine ⟨K,fn,?_,fun n m x y nm nx my => (rel n x y).mp (step n m x y nm nx my)⟩
  intro u hu x ux
  have eq := Z.1.eq_of_same_members u o (fun v => iff_of_false (hu v) (empty v))
  subst u
  exact fn.1.2 o a x (init o empty) ux ▸ sa.predecessor_mem

/-- A run increasing at every step and respecting the two bounds
stays within the schedule. Its state at time n is at least n. -/
theoremₛ state_bounds (hw : M.IsOmega w) (env : Envelope pairs w f g K)
    (run : M.IsSetFunctionFromTo pairs F w w)
    (init : ∀ o, (∀ x, ¬ M.mem x o) → Entry_d M o o F)
    (step : ∀ n m k j, M.SuccessorOf m n → Entry_d M n k F → Entry_d M m j F →
      M.mem k j ∧ ∀ x y, Entry_d M n x K → Entry_d M m y K → M.mem k x → M.mem j y) :
    ∀ n k, Entry_d M n k F → M.MemberSubset n k ∧ ∀ x, Entry_d M n x K → M.mem k x := by
  obtainₛ B,mem := ⟪n ∈ w | ∀ k, entry_sat_l(n,k,F) →
    n ⊆ k ∧ ∀ x, entry_sat_l(n,x,K) → k ∈ x⟫
  have all : M.MemberSubset w B := by
    apply hw.2
    constructor
    · obtain_dep ⟨o,empty,ho⟩ := hw.1.1
      refine ⟨o,empty,(mem o).mpr ⟨ho,?_⟩⟩
      intro k ok
      have eq := run.1.2 o o k (init o empty) ok
      subst k
      exact ⟨fun _ h => h,env.init o empty⟩
    intro n hn
    obtain ⟨nw,prev⟩ := (mem n).mp hn
    obtain_dep ⟨m,nm,hm⟩ := hw.1.2 n nw
    refine ⟨m,nm,(mem m).mpr ⟨hm,?_⟩⟩
    intro j mj
    obtain_dep ⟨k,nk⟩ := (run.2.1 n).mp nw
    have tr := ((hw.isOrdinal kp).mem (run.output_mem_of_pairMember mj)).transitive
    obtain ⟨kj,move⟩ := step n m k j nm nk mj
    constructor
    · intro i hi
      rcases (nm i).mp hi with lt | eq
      · exact tr k kj i ((prev k nk).1 i lt)
      have same := Z.1.eq_of_same_members i n eq
      subst i
      rcases (hw.isOrdinal kp).wellOrder.linear.compare n nw k (run.output_mem_of_pairMember nk)
        with eq | lt | gt
      · exact (Z.1.eq_of_same_members n k eq).symm ▸ kj
      · exact tr k kj n lt
      exact (KP.mem_irrefl_d kp k ((prev k nk).1 k gt)).elim
    intro y my
    obtain_dep ⟨x,nx⟩ := (env.fn.2.1 n).mp nw
    exact move x y nx my ((prev k nk).2 x nx)
  exact fun n k nk => ((mem n).mp (all n (run.input_mem_of_pairMember nk))).2 k nk

theoremₛ invariant (hw : M.IsOmega w) (env : Envelope pairs w f g K)
    (run : M.IsSetFunctionFromTo pairs F w w)
    (init : ∀ o, (∀ x, ¬ M.mem x o) → Entry_d M o o F)
    (step : ∀ n m k j, M.SuccessorOf m n → Entry_d M n k F → Entry_d M m j F →
      M.mem k j ∧ (Entry_d M k j f ∨ ∃ y, Entry_d M k y g ∧ (j = y ∨ M.mem j y))) :
    ∀ n k, Entry_d M n k F → M.MemberSubset n k ∧ ∀ x, Entry_d M n x K → M.mem k x := by
  apply state_bounds Z hw env run init
  intro n m k j nm nk mj
  obtain ⟨kj,move⟩ := step n m k j nm nk mj
  refine ⟨kj,?_⟩
  intro x y nx my kx
  have grow := env.step n m x y nm nx my k kx
  rcases move with small | ⟨z,kz,eq | lt⟩
  · exact grow j (.inl small)
  · exact eq.symm ▸ grow z (.inr kz)
  exact ((hw.isOrdinal kp).mem (env.fn.output_mem_of_pairMember my)).transitive z
    (grow z (.inr kz)) j lt

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
