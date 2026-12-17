import CategoryAdvance

/-! An internal eventual bound on all the extension costs of a single code. -/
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
set_predicate Estimate_d / estimate_m (w S R g) in M :=
  ⟪∀ s ∈ S, ∀ i ∈ w, ∃ k ∈ w, ∀ n ∈ w, k ∈ n →
    ∀ y, entry_sat_l(n,y,g) → ∃ b ∈ y, advance_sat_l(S,R,s,i,n,b)⟫

/-- There are only countably many pairs (word,row). A single function
eventually pays all their extension costs. -/
theoremₛ estimate (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (dense : DenseRows_d M w S R) :
    ∃ g, M.mem g N ∧ Estimate_d M w S R g := by
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨U,words,small⟩ := ZF.fseq_countable_space_l pairs zf hw refl
  have eq := unique_space Z space.1 words
  subst U
  obtainₛ P,prod := ⟪S × w⟫ using pairs
  have count := ZF.countable_product_l pairs zf hw small refl prod
  let ρ := ((Definable.nilEnv w).push S).push R
  let φ : BinarySchema 2 := {
    code := closedₛ ticket_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel v g : φ.denote ρ v g ↔ Ticket_d M S R v g :=
    readₛ ticket_sat_l M Z.1 ((ρ.push v).push g)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := P) (Y := N) (by
    intro v hv
    obtain_dep ⟨s,hs,i,hi,si⟩ := (prod v).mp hv
    obtain_dep ⟨g,fg,adv⟩ := ticket Z hw space.1 dense hs hi
    refine ⟨g,(space.2 g).mpr fg,(rel v g).mpr ?_⟩
    intro t j tj
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M si tj
    exact adv)
  obtainₛ Y,ran := ⟪ranₛ(J)⟫
  obtain_dep ⟨k,one⟩ := ZF.exists_hartogsNumber zf pairs w
  have ord := hw.isOrdinal kp
  have wk := (one.2 w ord).mpr refl
  obtain_dep ⟨g,fg,bound⟩ := countable_bounds Z hw one w Y wk
    (small_range Z ord count fn.1 fn.2.1 ran) (by
      intro f hy
      obtain_dep ⟨v,vf⟩ := (ran f).mp hy
      exact (space.2 f).mp (fn.output_mem_of_pairMember vf))
  refine ⟨g,(space.2 g).mpr fg,fun s hs i hi => ?_⟩
  obtain_dep ⟨v,si⟩ := (pairs).total s i
  obtain_dep ⟨f,hf,vf⟩ := fn.2.2 v ((prod v).mpr ⟨s,hs,i,hi,si⟩)
  obtain_dep ⟨m,hm,after⟩ := bound f ((ran f).mpr ⟨v,vf⟩)
  refine ⟨m,hm,fun n hn mn y ny => ?_⟩
  obtain_dep ⟨b,nb⟩ := (((space.2 f).mp hf).2.1 n).mp hn
  exact ⟨b,after n hn mn b y nb ny,(rel v f).mp (law v f vf) s i si n b nb⟩

theoremₛ escape (hw : M.IsOmega w) (ff : M.IsSetFunctionFromTo pairs f w w)
    (fg : M.IsSetFunctionFromTo pairs g w w) (no : ¬ LeStar M w f g) (hk : M.mem k w) :
    ∃ n, M.mem n w ∧ M.mem k n ∧ ∃ a y, Entry_d M n a f ∧ Entry_d M n y g ∧ M.mem y a := by
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨k,hk,fun n hn kn a y na ny => ?_⟩
  rcases (hw.isOrdinal kp).wellOrder.linear.compare a (ff.output_mem_of_pairMember na)
      y (fg.output_mem_of_pairMember ny) with eq | ay | ya
  · exact .inl (Z.1.eq_of_same_members a y eq)
  · exact .inr ay
  exact (bad ⟨n,hn,kn,a,y,na,ny,ya⟩).elim

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
