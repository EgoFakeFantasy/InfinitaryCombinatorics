import CategoryCrossing
import CategoryPartial

/-! A single unbounded choice makes enough trials available. -/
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
section
variable (M : Structure.{u})

set_predicate Fits_d / fits_m (h x y) in M :=
  ⟪∀ k ∈ x, ∀ j, entry_sat_l(k,j,h) → j ∈ y⟫

set_predicate Horizon_d / horizon_m (w h n z) in M :=
  ⟪∃ t ∈ w, Fits_d(h,n,t) ∧ Fits_d(h,t,z)⟫

set_predicate Horizons_d / horizons_m (w h H) in M :=
  ⟪∀ n z, entry_sat_l(n,z,H) → Horizon_d(w,h,n,z)⟫

set_predicate FitsAt_d / fitsAt_m (K h i) in M :=
  ⟪∃ m x y, Formula.satisfies_isSuccessor_iff(m,i) ∧
    entry_sat_l(i,x,K) ∧ entry_sat_l(m,y,K) ∧ Fits_d(h,x,y)⟫

set_predicate Trials_d / trials_m (w K h A) in M :=
  ⟪∀ i, i ∈ A ↔ i ∈ w ∧ FitsAt_d(K,h,i)⟫
end

/-- Two finite maxima, chosen without knowing the eventual run. -/
theoremₛ horizons (hw : M.IsOmega w) (fh : M.IsSetFunctionFromTo pairs h w w) :
    ∃ H, M.IsSetFunctionFromTo pairs H w w ∧ Horizons_d M w h H := by
  let ρ := ((Definable.nilEnv w).push w).push h
  let φ : BinarySchema 2 := {
    code := closedₛ horizon_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n z : φ.denote ρ n z ↔ Horizon_d M w h n z :=
    readₛ horizon_sat_l M Z.1 ((ρ.push n).push z)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro n hn
    obtain_dep ⟨t,ht,first⟩ := ZF.omega_prefix_bound_l zf hw fh hn
    obtain_dep ⟨z,hz,second⟩ := ZF.omega_prefix_bound_l zf hw fh ht
    exact ⟨z,hz,(rel n z).mpr ⟨t,ht,fun k hk j => first k j (.inl hk),
      fun k hk j => second k j (.inl hk)⟩⟩)
  exact ⟨H,fn,fun n z nz => (rel n z).mp (law n z nz)⟩

include Z in
theoremₛ below_cut (hw : M.IsOmega w) (hx : M.mem x w) (hy : M.mem y w) (no : ¬ M.mem x y) :
    M.MemberSubset y x := by
  have ord := hw.isOrdinal kp
  rcases ord.compare_eq_l Z.1 hx hy with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact (no lt).elim
  exact (ord.mem hx).transitive.memberSubset gt

include Z in
theoremₛ fits_or_smaller (hw : M.IsOmega w) (ht : M.mem t w) (hy : M.mem y w)
    (fit : Fits_d M h x t) : Fits_d M h x y ∨ M.mem y t := by
  by_cases small : M.mem y t
  · exact .inr small
  exact .inl fun k hk j kj => below_cut Z hw hy ht small j (fit k hk j kj)

/-- At a match g(n) = H(n), let K(i) ≤ n < K(i+1). If trial i
fails, K(i+1) falls below the first maximum. A second failure would
give K(i+2) < H(n), contrary to g(n) < K(i+2). -/
theoremₛ good_trials (hw : M.IsOmega w) (env : Envelope pairs w f g K)
    (ff : M.IsSetFunctionFromTo pairs f w w) (inc : ∀ k j, Entry_d M k j f → M.mem k j)
    (bounds : Horizons_d M w h H) (hits : Stem.Matches_d M w g H) :
    ∃ A, InfiniteReal_d M w A ∧ Trials_d M w K h A := by
  obtainₛ A,mem := ⟪i ∈ w | fitsAt_sat_l(K,h,i)⟫
  refine ⟨A,⟨fun i hi => ((mem i).mp hi).1,?_⟩,mem⟩
  intro a ha
  have ord := hw.isOrdinal kp
  obtain_dep ⟨b,ab,hb⟩ := hw.1.2 a ha
  obtain_dep ⟨r,hr,br⟩ := env.fn.2.2 b hb
  obtain_dep ⟨l,hl,al,rl⟩ := above_two Z hw ha hr
  obtain_dep ⟨n,hn,ln,z,hz,nz,matchH⟩ := hits l hl
  have tr := (ord.mem hn).transitive l ln
  obtain_dep ⟨i,m,x,y,ai,im,ix,my,early,late⟩ :=
    crossing Z hw env.fn (envelope_large Z hw env ff inc) hn (tr a al) ab br (tr r rl)
  have hi := env.fn.input_mem_of_pairMember ix
  have hm := env.fn.input_mem_of_pairMember my
  have hy := env.fn.output_mem_of_pairMember my
  obtain_dep ⟨t,ht,first,second⟩ := bounds n z matchH
  have sub := below_cut Z hw hn (env.fn.output_mem_of_pairMember ix) early
  have small : Fits_d M h x t := fun k hk => first k (sub k hk)
  rcases fits_or_smaller Z hw ht hy small with ok | yt
  · exact ⟨i,(mem i).mpr ⟨hi,m,x,y,im,ix,my,ok⟩,ai⟩
  obtain_dep ⟨j,mj,hj⟩ := hw.1.2 m hm
  obtain_dep ⟨p,hp,jp⟩ := env.fn.2.2 j hj
  have cap : Fits_d M h y z := fun k hk => second k ((ord.mem ht).transitive y yt k hk)
  rcases fits_or_smaller Z hw hz hp cap with ok | pz
  · exact ⟨m,(mem m).mpr ⟨hm,j,y,p,mj,my,jp,ok⟩,
      (ord.mem hm).transitive i im.predecessor_mem a ai⟩
  have zp := env.step m j y p mj my jp n late z (.inr nz)
  exact (KP.mem_irrefl_d kp z ((ord.mem hz).transitive p pz z zp)).elim

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
