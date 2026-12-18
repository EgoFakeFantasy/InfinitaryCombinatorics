import CategoryWords

/-! Internal fusion on subspaces of Baire space. -/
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
private set_predicate Progress_d / progress_m (S R i s t) in M :=
  ⟪s ⊆ t ∧ (∃ a, entry_sat_l(i,a,t)) ∧
      ∃ u ∈ S, entry_sat_l(i,u,R) ∧ u ⊆ t⟫

private set_predicate Digit_d / digit_m (F i a) in M :=
  ⟪∃ k s, entry_sat_l(k,s,F) ∧ entry_sat_l(i,a,s)⟫
end

/-- The union has exactly the digits of the words, with no assumption
on the external well-foundedness of the indexing order. -/
private theoremₛ join_words (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (sub : M.MemberSubset X S) (fn : M.IsSetFunctionFromTo pairs F w X)
    (chain : ∀ k l s t, M.mem k l → Entry_d M k s F → Entry_d M l t F → M.MemberSubset s t)
    (total : ∀ i, M.mem i w → ∃ a, Digit_d M F i a) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ ∀ i a, Entry_d M i a g ↔ Digit_d M F i a := by
  let ρ := (Definable.nilEnv w).push F
  let φ : BinarySchema 1 := {
    code := closedₛ digit_m (.bound 2) (.bound 1) .newest }
  have rel i a : φ.denote ρ i a ↔ Digit_d M F i a :=
    readₛ digit_sat_l M Z.1 ((ρ.push i).push a)
      (.bound 2) (.bound 1) .newest
  have word {k s} (ks : Entry_d M k s F) := (space s).mp (sub s (fn.output_mem_of_pairMember ks))
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨a,k,s,ks,ia⟩ := total i hi
    obtain_dep ⟨_,_,fs⟩ := word ks
    exact ⟨a,fs.output_mem_of_pairMember ia,(rel i a).mpr ⟨k,s,ks,ia⟩⟩)
  refine ⟨g,fg,fun i a => ⟨fun h => (rel i a).mp (law i a h),?_⟩⟩
  rintro ⟨k,s,ks,ia⟩
  obtain_dep ⟨n,hn,fs⟩ := word ks
  have hi := (hw.isOrdinal kp).transitive n hn i (fs.input_mem_of_pairMember ia)
  obtain_dep ⟨x,ix⟩ := (fg.2.1 i).mp hi
  obtain_dep ⟨l,t,lt,tx⟩ := (rel i x).mp (law i x ix)
  obtain_dep ⟨_,_,ft⟩ := word lt
  suffices x = a from this ▸ ix
  rcases (hw.isOrdinal kp).wellOrder.linear.compare k (fn.input_mem_of_pairMember ks)
      l (fn.input_mem_of_pairMember lt) with eq | kl | lk
  · have eq' := fn.1.2 l s t (Z.1.eq_of_same_members k l eq ▸ ks) lt
    subst t
    exact fs.1.2 i x a tx ia
  · exact ft.1.2 i x a tx (entry_le (chain k l s t kl ks lt) ia)
  exact fs.1.2 i x a (entry_le (chain l k t s lk lt ks) tx) ia

/-- Baire fusion inside any nonempty set of allowable words. Each
extension must settle the next digit and enter the next dense open. -/
theoremₛ fusion (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (sub : M.MemberSubset X S) (start : M.mem s X)
    (advance : ∀ i, M.mem i w → ∀ t, M.mem t X →
      ∃ r, M.mem r X ∧ M.MemberSubset t r ∧ (∃ a, Entry_d M i a r) ∧
        ∃ u, M.mem u S ∧ Entry_d M i u R ∧ M.MemberSubset u r) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Meets_d M w S R g ∧
      ∀ i a, Entry_d M i a g → ∃ r, M.mem r X ∧ Entry_d M i a r := by
  let ρ := ((Definable.nilEnv w).push S).push R
  let φ : UnarySchema (2+2) := {
    code := closedₛ progress_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i s t : φ.denote ((ρ.push i).push s) t ↔ Progress_d M S R i s t :=
    readₛ progress_sat_l M Z.1 (((ρ.push i).push s).push t)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,_,steps⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw start (by
    intro i t hi ht
    obtain_dep ⟨r,hr,progress⟩ := advance i hi t ht
    exact ⟨r,hr,(rel i t r).mpr progress⟩)
  have step i j t r ij it jr := (rel i t r).mp (steps i j t r ij it jr)
  let ψ : BinarySchema 0 := { code := closedₛ Formula.subset (.bound 1) .newest }
  have le a b : ψ.denote (Definable.nilEnv w) a b ↔ M.MemberSubset a b :=
    readₛ Formula.satisfies_subset_iff (((Definable.nilEnv w).push a).push b) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf ψ (Definable.nilEnv w) hw fn
    (fun a b c _ _ _ h g => (le a c).mpr fun v hv => (le b c).mp g v ((le a b).mp h v hv))
    (fun i j t r ij it jr => (le t r).mpr (step i j t r ij it jr).1)
  have stage i (hi : M.mem i w) :
      ∃ j r, Entry_d M j r F ∧ (∃ a, Entry_d M i a r) ∧
        ∃ u, M.mem u S ∧ Entry_d M i u R ∧ M.MemberSubset u r := by
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨t,it⟩ := (fn.2.1 i).mp hi
    obtain_dep ⟨r,jr⟩ := (fn.2.1 j).mp hj
    exact ⟨j,r,jr,(step i j t r ij it jr).2⟩
  obtain_dep ⟨g,fg,law⟩ := join_words Z hw space sub fn
    (fun k l t r kl kt lr => (le t r).mp (chain k l t r kl kt lr)) (by
      intro i hi
      obtain_dep ⟨j,r,jr,⟨a,ia⟩,_⟩ := stage i hi
      exact ⟨a,j,r,jr,ia⟩)
  refine ⟨g,fg,?_,?_⟩
  · intro i hi
    obtain_dep ⟨j,r,jr,_,u,hu,iu,ur⟩ := stage i hi
    obtain_dep ⟨_,_,fu⟩ := (space u).mp hu
    exact ⟨u,hu,iu,graph_le Z fu (fun k a ka => (law k a).mpr ⟨j,r,jr,entry_le ur ka⟩)⟩
  intro i a ia
  obtain_dep ⟨j,r,jr,ar⟩ := (law i a).mp ia
  exact ⟨r,fn.output_mem_of_pairMember jr,ar⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
