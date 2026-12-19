import FineAccumulation

/-! # The regressive club in the generic case

The steering sequence is only weakly increasing. Assign every retained
ordinal its first index in the entire sequence. This gives a genuine
strictly increasing function into a < β, without a choice principle. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e z d C : M.Domain}

variable {Z : M.Models ZF}

set_predicate Assign_d / assign_m (U B W s β p q b a x i) in M :=
  ⟪i ∈ a ∧ Value_d(U,B,W,s,β,p,q,b,i,x) ∧
    ∀ j ∈ i, ¬ Value_d(U,B,W,s,β,p,q,b,j,x)⟫

theoremₛ Assign_d.unique (Z : M.Models ZF) (ao : M.IsOrdinal a)
    (f : Assign_d U B W s β p q b a x i) (g : Assign_d U B W s β p q b a x j) :
    i = j := by
  rcases ao.compare_eq_l Z.1 f.1 g.1 with e|ij|ji
  · exact e
  · exact (g.2.2 _ ij f.2.1).elim
  · exact (f.2.2 _ ji g.2.1).elim

theoremₛ Row_d.assign (H : Approach Z ω U B W s β p q b a)
    (h : Row_d U B W s β p q b a C) (xc : M.mem x C) :
    ∃ i, Assign_d U B W s β p q b a x i := by
  obtain ⟨i,u,v⟩ := (h x).mp xc
  obtainₛ D, d := ⟪j ∈ a | Value_d(U,B,W,s,β,p,q,b,j,x)⟫
  obtain ⟨l,ld,min⟩ := H.al.1.least_eq_l Z.1 (fun j h => ((d j).mp h).1)
    ⟨i,(d i).mpr ⟨u.1,v⟩⟩
  obtain ⟨la,w⟩ := (d l).mp ld
  refine ⟨l,la,w,?_⟩
  intro j jl g
  have ja := H.al.1.transitive l la j jl
  have sub := or_sub (H.al.1.mem ja) (min j ((d j).mpr ⟨ja,g⟩))
  exact KP.mem_irrefl_d (ZF.modelsKP Z) j (sub j jl)

theoremₛ Row_d.short (H : Approach Z ω U B W s β p q b a)
    (h : Row_d U B W s β p q b a C) : Short a C := by
  let ρ : Env M 9 := (⟨fun _ => U,fun _ => U⟩ : Env M 1).push B |>.push W |>.push s |>.push β
    |>.push p |>.push q |>.push b |>.push a
  let φ : BinarySchema 9 := {
    code := closedₛ assign_m
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read x i : φ.denote ρ x i ↔ Assign_d U B W s β p q b a x i :=
    readₛ assign_sat_l Z.1 ..

  obtain ⟨f,hf,g⟩ := ZF.exists_setFunctionFromTo_of_denote Z (pairs Z)
    φ ρ (source := C) (target := a)
    (fun x xc => (h.assign H xc).imp fun i d => (read x i).mpr d)
    (fun x _ i j xi xj => ((read x i).mp xi).unique Z H.al.1 ((read x j).mp xj))
    (fun x i _ xi => ((read x i).mp xi).1)
  refine ⟨f,fn0_of_function_l (ZF.modelsKP Z) hf,?_⟩
  intro x y i j xy xi yj
  have u := (read x i).mp ((g x i).mp xi).2
  have v := (read y j).mp ((g y j).mp yj).2
  exact u.2.1.strict H.toCritical H.al.1 u.1 v.1 v.2.1 xy

theoremₛ Driver.regressive (H : Driver Z ω U B W s β p q b a) :
    ∃ C, Row_d U B W s β p q b a C ∧ ClubIn C β ∧
      (∃ τ, M.mem τ β ∧ Short τ C) ∧
      ∀ d, Acc C β d → ∃ e, Index U B W s β p q b a d e := by
  obtain ⟨C,row⟩ := row_ex Z U B W s β p q b a
  exact ⟨C,row,row.club H,⟨a,H.ab,row.short H.toApproach⟩,fun d => row.index H⟩

end InfinitaryCombinatorics.Jensen.Fine
