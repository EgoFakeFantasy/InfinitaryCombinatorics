import DiamondPlusCount

/-! # One internal graph of small families

Below and at μ we take the empty family. Above μ we choose a
bound for the collapse and collect all records at that bound.
The choice is made once, before the target set is given.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.DiamondPlus
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Profile_d / profilePlus_m (ω μ κ i A) in M using I :=
  ⟪(μ ∉ i ∧ ∀ y, y ∉ A) ∨
    (μ ∈ i ∧ ∃ d ∈ κ, Bound_d(ω,μ,i,d) ∧ ∃ T N, Layer_d(ω,d,T,N) ∧
      ∀ y, y ∈ A ↔ Record_d(ω,i,T,y))⟫

theoremₛ profile_ex (H : M.Models ZFL) (s : Successor (lZF H) ω μ κ)
    (ik : M.mem i κ) (pow : M.IsPowerSetOf P κ) :
    ∃ A, M.MemberSubset A P ∧ Profile_d (pairs (lZF H)) ω μ κ i A := by
  let Z := lZF H
  let I := pairs Z
  by_cases mi : M.mem μ i
  · obtain ⟨d,dk,bd⟩ := bound_ex H s ik mi
    have hw := s.base.hw
    have wm := (ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I s.inf.1 s.inf.2
    have wd : M.MemberSubset ω d := by
      obtain ⟨c,cd,b,bc,a,ab,ia,_⟩ := bd
      have od := s.base.ord.mem dk
      have ad := od.transitive _ (od.transitive _ cd _ bc) _ ab
      have md := od.transitive _ (od.transitive _ ad _ ia) _ mi
      exact sub_comp (or_sub s.inf.1.1 wm) (od.transitive _ md)
    obtain ⟨T,N,t⟩ := layer_ex Z (s.base.ord.mem dk) wd
    obtainₛ A, read := ⟪y ∈ P | Record_d(ω,i,T,y)⟫ using I
    refine ⟨A,fun _ m => ((read _).mp m).1,.inr ⟨mi,d,dk,bd,T,N,t,?_⟩⟩
    intro y
    exact ⟨fun m => ((read _).mp m).2,fun a => (read _).mpr
      ⟨(pow _).mpr (sub_comp a.1 (s.base.ord.transitive _ ik)),a⟩⟩
  obtainₛ A, emp := ⟪∅[M]⟫
  exact ⟨A,fun _ m => (emp _ m).elim,.inl ⟨mi,emp⟩⟩

theoremₛ Profile_d.width (a : Profile_d (pairs Z) ω μ κ i A)
    (s : Successor Z ω μ κ) (ik : M.mem i κ) :
    M.CardinalLessOrEqual (pairs Z) A i ∧ ∀ y, M.mem y A → M.MemberSubset y i := by
  rcases a with ⟨_,e⟩|⟨mi,d,dk,_,T,N,l,r⟩
  · exact ⟨ZF.exists_inclusionInjection Z (pairs Z) (fun _ m => (e _ m).elim),
      fun _ m => (e _ m).elim⟩
  exact ⟨s.width mi (s.base.ord.mem ik) (records_small (i := i) s.base
    (small_carrier s.base l dk) (fun _ m => (r _).mp m)),fun _ m => ((r _).mp m).1⟩

theoremₛ profiles (H : M.Models ZFL) (s : Successor (lZF H) ω μ κ)
    (pow : M.IsPowerSetOf P κ) (fam : M.IsPowerSetOf F P) :
    ∃ D, Fn0_d κ F D ∧ ∀ i A, Rd_entry_d i A D → Profile_d (pairs (lZF H)) ω μ κ i A := by
  let Z := lZF H
  let ρ : Env M 3 := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push μ).push κ
  let φ : BinarySchema 3 := {code := closedₛ (profilePlus_m (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)}
  have read i A : φ.denote ρ i A ↔ Profile_d (pairs Z) ω μ κ i A :=
    readₛ profilePlus_sat_l (pairs Z) Z.1 ..
  obtain ⟨D,f,r⟩ := ZFC.uniformize_formula_l (pairs Z) s.base.choice φ ρ (X := κ) (Y := F)
    (fun i ik => by
      obtain ⟨A,m,p⟩ := profile_ex H s ik pow
      exact ⟨A,(fam _).mpr m,(read _ _).mpr p⟩)
  exact ⟨D,fn0_of_function_l (ZF.modelsKP Z) f,fun _ _ e => (read _ _).mp (r _ _ e)⟩

end InfinitaryCombinatorics.Jensen.DiamondPlus
