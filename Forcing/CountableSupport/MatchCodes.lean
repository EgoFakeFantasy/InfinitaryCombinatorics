import SplittingNumbers
import CategorySchedule

/-! A strong finite intersection family of trials for cofinal agreement. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory.Pseudo
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
variable {o : M.Domain}

section
variable (M : Structure.{u})

/-- The initial digit m of a trial word t is a cutoff. Matching f
must take place strictly later, so we may overwrite an old prefix. -/
set_predicate Agrees_d / agrees_m (w f m t) in M :=
  ⟪∃ i ∈ w, m ∈ i ∧ ∃ x ∈ w, entry_sat_l(i,x,t) ∧ entry_sat_l(i,x,f)⟫

set_predicate Trial_d / trial_m (w o J f k j) in M :=
  ⟪∃ t, entry_sat_l(j,t,J) ∧ ∃ m ∈ w, entry_sat_l(o,m,t) ∧ k ∈ m ∧ Agrees_d(w,f,m,t)⟫

set_predicate Trials_d / trials_m (w o J f k A) in M :=
  ⟪∀ j, j ∈ A ↔ j ∈ w ∧ Trial_d(w,o,J,f,k,j)⟫

private set_predicate Possible_d / possible_m (w o J S U H) in M :=
  ⟪H ⊆ U → ∃ b ∈ w, ∀ m ∈ w, b ∈ m → ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧
    ∀ r ∈ S, t ⊆ r → entry_sat_l(o,m,r) →
      ∀ j ∈ w, entry_sat_l(j,r,J) → ∀ A ∈ H, j ∈ A⟫
end

theoremₛ write_match (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (ff : M.IsSetFunctionFromTo pairs f w w) (hm : M.mem m w) (hs : M.mem s S) :
    ∃ t, M.mem t S ∧ M.MemberSubset s t ∧ Agrees_d M w f m t := by
  obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
  obtain_dep ⟨j,hj,nj,mj⟩ := above_two Z hw hn hm
  obtain_dep ⟨x,hx,jx⟩ := ff.2.2 j hj
  obtain_dep ⟨l,jl,hl⟩ := hw.1.2 j hj
  have sub : M.MemberSubset n l := fun i hi =>
    (jl i).mpr (.inl (((hw.isOrdinal kp).mem hj).transitive n nj i hi))
  obtain_dep ⟨t,ft,st,put⟩ := pad Z fs sub hx
  exact ⟨t,(space t).mpr ⟨l,hl,ft⟩,st,j,hj,mj,x,hx,put j jl.predecessor_mem
    (fun h => KP.mem_irrefl_d kp j (((hw.isOrdinal kp).mem hj).transitive n nj j h)),jx⟩

/-- Simultaneous agreement with a finite list. First raise the
threshold above all the requests, then write one match at a time. -/
private theoremₛ possible (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (req : ∀ A, M.mem A U → ∃ f k, M.IsSetFunctionFromTo pairs f w w ∧ M.mem k w ∧
      Trials_d M w o J f k A) (fin : Finite_d pairs w H) : Possible_d M w o J S U H := by
  let ρ := (((((Definable.nilEnv w).push w).push o).push J).push S).push U
  let φ : UnarySchema 5 := {
    code := closedₛ possible_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read H : φ.denote ρ H ↔ Possible_d M w o J S U H :=
    readₛ possible_sat_l M Z.1 (ρ.push H) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  apply (read H).mp
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ H fin
  · intro E empty
    obtain_dep ⟨z,_,hz⟩ := hw.1.1
    exact (read E).mpr (fun _ => ⟨z,hz,fun _ _ _ s hs =>
      ⟨s,hs,fun _ h => h,fun _ _ _ _ _ _ _ A ha => (empty A ha).elim⟩⟩)
  intro G A L _ ih ins
  apply (read L).mpr
  intro sub
  obtain_dep ⟨f,k,ff,hk,test⟩ := req A (sub A ((ins A).mpr (.inr rfl)))
  obtain_dep ⟨b,hb,old⟩ := (read G).mp ih (fun x hx => sub x ((ins x).mpr (.inl hx)))
  obtain_dep ⟨a,ha,ba,ka⟩ := above_two Z hw hb hk
  refine ⟨a,ha,?_⟩
  intro m hm am s hs
  have trans := ((hw.isOrdinal kp).mem hm).transitive
  obtain_dep ⟨u,hu,su,i,hi,mi,x,hx,ix,fx⟩ := write_match Z hw space ff hm hs
  obtain_dep ⟨t,ht,ut,prev⟩ := old m hm (trans a am b ba) u hu
  refine ⟨t,ht,fun z hz => ut z (su z hz),?_⟩
  intro r hr tr om j hj jr X hX
  rcases (ins X).mp hX with g | rfl
  · exact prev r hr tr om j hj jr X g
  exact (test j).mpr ⟨hj,r,jr,m,hm,om,trans a am k ka,i,hi,mi,x,hx,entry_le tr (entry_le ut ix),fx⟩

theoremₛ trials_centered (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (empty : ∀ x, ¬ M.mem x o) (ho : M.mem o w) (plan : Schedule pairs w S J)
    (req : ∀ A, M.mem A U → ∃ f k, M.IsSetFunctionFromTo pairs f w w ∧ M.mem k w ∧
      Trials_d M w o J f k A) : Fi_free_centered_d pairs w w U := by
  rintro X ⟨H,sub,fin,meet⟩
  obtain_dep ⟨b,hb,ok⟩ := possible Z hw space req fin sub
  obtain_dep ⟨m,bm,hm⟩ := hw.1.2 b hb
  obtain_dep ⟨l,ol,hl⟩ := hw.1.2 o ho
  obtain_dep ⟨s,fs,_,put⟩ := pad Z
    (show M.IsSetFunctionFromTo pairs o o w from
      ⟨(Structure.IsSequenceOfLength.empty pairs empty).2.1,
        (Structure.IsSequenceOfLength.empty pairs empty).2.2,fun x hx => (empty x hx).elim⟩)
    (m := l) (fun x hx => (empty x hx).elim) hm
  obtain_dep ⟨t,ht,st,all⟩ := ok m hm bm.predecessor_mem s ((space s).mpr ⟨l,hl,fs⟩)
  apply (Characteristics.infinite_iff Z hw (fun j hj => ((meet j).mp hj).1)).mpr
  intro i hi
  obtain_dep ⟨j,hj,ij,jt⟩ := plan.2 t ht i hi
  exact ⟨j,(meet j).mpr ⟨hj,all t ht (fun _ h => h)
    (entry_le st (put o ol.predecessor_mem (empty o))) j hj jt⟩,ij⟩

end BaireCategory.Pseudo

end InfinitaryCombinatorics.CountableSupport
