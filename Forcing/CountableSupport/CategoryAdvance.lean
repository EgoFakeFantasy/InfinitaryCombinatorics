import CategoryBox
import CountableBounds

/-! Budgets for extending a given word into a given dense row. -/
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

/-- A finite extension meeting the row, with zero padding below n.
New nonzero digits must be paid for by the single budget b. -/
set_predicate Advance_d / advance_m (S R s i n b) in M :=
  ⟪∃ t ∈ S, s ⊆ t ∧ entry_sat_l(i,t,R) ∧ (∃ a, entry_sat_l(i,a,t)) ∧
    ∀ j a, entry_sat_l(j,a,t) → entry_sat_l(j,a,s) ∨ (∀ z, ¬ z ∈ a) ∨
      ((n ∈ j ∨ Formula.satisfies_extensionalEq_iff_eq(n,j)) ∧ a ∈ b)⟫

set_predicate Ticket_d / ticket_m (S R v g) in M :=
  ⟪∀ s i, kpair_sat_l(v,s,i) → ∀ n b, entry_sat_l(n,b,g) → Advance_d(S,R,s,i,n,b)⟫
end

theoremₛ word_bound (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (ht : M.mem t S) : ∃ b, M.mem b w ∧ ∀ j a, Entry_d M j a t → M.mem a b := by
  obtain_dep ⟨l,hl,ft⟩ := (space t).mp ht
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨f,ff,tf,_⟩ := pad Z ft ((hw.isOrdinal kp).transitive.memberSubset hl) ho
  obtain_dep ⟨b,hb,law⟩ := ZF.omega_prefix_bound_l zf hw ff hl
  exact ⟨b,hb,fun j a ja => law j a (.inl (ft.input_mem_of_pairMember ja)) (entry_le tf ja)⟩

theoremₛ advance (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (dense : DenseRows_d M w S R) (hs : M.mem s S) (hi : M.mem i w) (hn : M.mem n w) :
    ∃ b, M.mem b w ∧ Advance_d M S R s i n b := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨m,hm,fs⟩ := (space s).mp hs
  obtain_dep ⟨k,hk,mk,ik⟩ := above_two Z hw hm hi
  obtain_dep ⟨l,hl,kl,nl⟩ := above_two Z hw hk hn
  have ord := hw.isOrdinal kp
  have tr := (ord.mem hl).transitive
  obtain_dep ⟨u,fu,su,padding⟩ := pad Z fs (tr.memberSubset (tr k kl m mk)) ho
  obtain_dep ⟨t,ht,ut,it⟩ := dense i hi u ((space u).mpr ⟨l,hl,fu⟩)
  obtain_dep ⟨a,ia⟩ := (fu.2.1 i).mp (tr k kl i ik)
  obtain_dep ⟨b,hb,bound⟩ := word_bound Z hw space ht
  refine ⟨b,hb,t,ht,fun v hv => ut v (su v hv),it,⟨a,entry_le ut ia⟩,?_⟩
  intro j x jx
  obtain_dep ⟨d,hd,ft⟩ := (space t).mp ht
  by_cases old : M.mem j m
  · obtain_dep ⟨y,jy⟩ := (fs.2.1 j).mp old
    exact .inl (ft.1.2 j y x (entry_le ut (entry_le su jy)) jx ▸ jy)
  by_cases early : M.mem j l
  · have eq := ft.1.2 j o x (entry_le ut (padding j early old)) jx
    exact .inr (.inl (eq ▸ empty))
  refine .inr (.inr ⟨?_,bound j x jx⟩)
  have hj := ord.transitive d hd j (ft.input_mem_of_pairMember jx)
  rcases ord.wellOrder.linear.compare n hn j hj with eq | nj | jn
  · exact .inr (Z.1.eq_of_same_members n j eq)
  · exact .inl nj
  exact (early (tr n nl j jn)).elim

theoremₛ ticket (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (dense : DenseRows_d M w S R) (hs : M.mem s S) (hi : M.mem i w) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ ∀ n b, Entry_d M n b g → Advance_d M S R s i n b := by
  let ρ := ((((Definable.nilEnv w).push S).push R).push s).push i
  let φ : BinarySchema 4 := {
    code := closedₛ advance_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n b : φ.denote ρ n b ↔ Advance_d M S R s i n b :=
    readₛ advance_sat_l M Z.1 ((ρ.push n).push b)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro n hn
    obtain_dep ⟨b,hb,test⟩ := advance Z hw space dense hs hi hn
    exact ⟨b,hb,(rel n b).mpr test⟩)
  exact ⟨g,fg,fun n b nb => (rel n b).mp (law n b nb)⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
