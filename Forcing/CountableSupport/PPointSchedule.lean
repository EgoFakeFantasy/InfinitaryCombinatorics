import PPointBatches

/-! An internally finite schedule of possible earlier responses. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace PPoint
open RowQuotient
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}

variable (M : Structure.{u}) in
set_predicate Next_d / next_m (w V H G i E F) in M :=
  ⟪∀ n ∈ w, Formula.satisfies_isSuccessor_iff(n,i) → expand_sat_l(V,H,G,n,E,F)⟫

structure Schedule (I : kpair_convention_l.Interpretation M) (w Q V H G p F : M.Domain) : Prop where
  row : ∀ n, M.mem n w → ∃ E, Entry_d M n E F
  unique : ∀ n E J, Entry_d M n E F → Entry_d M n J F → E = J
  finite : ∀ n E, Entry_d M n E F → M.MemberSubset E Q ∧ Finite_d I w E
  start : ∀ n E, Entry_d M n E F → M.mem p E
  expand : ∀ i n E J, M.mem i n → Entry_d M i E F → Entry_d M n J F → Expand_d M V H G n E J

/-- The nth batch contains the initial state and an answer at
cutoff n to every state from any strictly earlier batch. -/
theoremₛ schedule (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs G Q D)
    (law : ∀ p X, Entry_d M p X G → Possible_d M w Q V H p X) (hp : M.mem p Q) :
    ∃ F, Schedule pairs w Q V H G p F := by
  obtainₛ P,pow := ⟪𝒫(Q)⟫
  obtainₛ W,cut := ⟪E ∈ P | finite_sat_l(w,E)⟫ using pairs
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtainₛ I,ins := ⟪o ∪ {p}⟫
  have start : M.mem I W := by
    refine (cut I).mpr ⟨(pow I).mpr ?_,
      ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) ins⟩
    intro x hx
    rcases (ins x).mp hx with h | rfl
    · exact (empty x h).elim
    exact hp
  let ρ := ((((Definable.nilEnv w).push w).push V).push H).push G
  let φ : UnarySchema (4+2) := {
    code := closedₛ next_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i E F : φ.denote ((ρ.push i).push E) F ↔ Next_d M w V H G i E F :=
    readₛ next_sat_l M Z.1 (((ρ.push i).push E).push F)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,f,init,step⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw start (by
    intro i E hi he
    obtain_dep ⟨n,si,hn⟩ := hw.1.2 i hi
    obtain ⟨hs,fin⟩ := (cut E).mp he
    obtain_dep ⟨J,jq,tiny,x⟩ := grow Z hw fn law hn fin ((pow E).mp hs)
    exact ⟨J,(cut J).mpr ⟨(pow J).mpr jq,tiny⟩,(rel i E J).mpr
      fun k _ sk => (si.eq Z.1 sk) ▸ x⟩)
  have move i n E J (sn : M.SuccessorOf n i) (ie : Entry_d M i E F) (nj : Entry_d M n J F) :=
    (rel i E J).mp (step i n E J sn ie nj) n (f.input_mem_of_pairMember nj) sn
  let ψ : BinarySchema 0 := { code := closedₛ Formula.subset (.bound 1) .newest }
  have le a b : ψ.denote (Definable.nilEnv w) a b ↔ M.MemberSubset a b :=
    readₛ Formula.satisfies_subset_iff (((Definable.nilEnv w).push a).push b) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf ψ (Definable.nilEnv w) hw f
    (fun a b c _ _ _ h g => (le a c).mpr fun v hv => (le b c).mp g v ((le a b).mp h v hv))
    (fun i j a b ij ia jb => (le a b).mpr (move i j a b ij ia jb).1)
  have mono i n E J (lt : M.mem i n ∨ i = n) (ie : Entry_d M i E F) (nj : Entry_d M n J F) :
      M.MemberSubset E J := by
    rcases lt with lt | rfl
    · exact (le E J).mp (chain i n E J lt ie nj)
    exact fun x h => f.1.2 _ E J ie nj ▸ h
  refine ⟨F,fun n hn => ?_,f.1.2,?_,?_,?_⟩
  · obtain_dep ⟨E,_,ne⟩ := f.2.2 n hn
    exact ⟨E,ne⟩
  · intro n E ne
    obtain ⟨ep,fin⟩ := (cut E).mp (f.output_mem_of_pairMember ne)
    exact ⟨(pow E).mp ep,fin⟩
  · intro n E ne
    have lt : M.mem o n ∨ o = n := by
      rcases (hw.isOrdinal kp).wellOrder.linear.compare o ho n (f.input_mem_of_pairMember ne)
        with eq | lt | gt
      · exact .inr (Z.1.eq_of_same_members o n eq)
      · exact .inl lt
      exact (empty n gt).elim
    exact mono o n I E lt (init o empty) ne p ((ins p).mpr (.inr rfl))
  intro i n E J lt ie nj
  obtain_dep ⟨k,hk,sn⟩ := hw.exists_predecessor_of_mem_of_nonempty zf
    (f.input_mem_of_pairMember nj) ⟨i,lt⟩
  obtain_dep ⟨L,_,kl⟩ := f.2.2 k hk
  have el := mono i k E L (((sn i).mp lt).imp_right (Z.1.eq_of_same_members i k)) ie kl
  have x := move k n L J sn kl nj
  exact ⟨fun t h => x.1 t (el t h),fun t h => x.2 t (el t h)⟩

end PPoint
end InfinitaryCombinatorics.CountableSupport
