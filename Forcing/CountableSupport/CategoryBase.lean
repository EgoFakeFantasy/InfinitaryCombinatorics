import CategoryMembership

/-! The coded cofinal base and the two extremal computations. -/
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

open InternalRelation

variable (M : Structure.{u}) in
private set_predicate Exceptional_d / exceptional_m (w S N R X) in M :=
  ⟪∀ f, f ∈ X ↔ f ∈ N ∧ ¬ meets_sat_l(w,S,R,f)⟫

/-- A cofinal family of at most continuum many meager sets. The full
ideal need not have cardinality continuum. -/
theoremₛ base_size (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (py : M.IsPowerSetOf P w) (card : M.IsCardinalOf pairs c P) :
    (inclusion M w S N).Upper pairs c := by
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨L,words,small⟩ := ZF.fseq_countable_space_l pairs zf hw refl
  have eq := unique_space Z space.1 words
  subst L
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtainₛ Q,power := ⟪𝒫(W)⟫
  obtainₛ D,mem := ⟪R ∈ Q | denseRows_sat_l(w,S,R)⟫
  obtain_dep ⟨i,hi⟩ := ZF.countable_product_l pairs zf hw refl small prod
  obtain_dep ⟨j,hj⟩ := ZF.power_injection_l pairs zf power py hi
  obtain_dep ⟨k,hk⟩ := card.2.symm zf pairs
  obtain_dep ⟨d,hd⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset D Q from fun R hr => ((mem R).mp hr).1)
  obtain_dep ⟨l,hl⟩ := ZF.exists_compositionInjection zf pairs hd hj
  have count := ZF.exists_compositionInjection zf pairs hl hk.1
  obtainₛ T,pt := ⟪𝒫(N)⟫
  let ρ := (((Definable.nilEnv w).push w).push S).push N
  let φ : BinarySchema 3 := {
    code := closedₛ exceptional_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel R X : φ.denote ρ R X ↔ Exceptional_d M w S N R X :=
    readₛ exceptional_sat_l M Z.1 ((ρ.push R).push X)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := T) (by
    intro R _
    obtainₛ X,test := ⟪f ∈ N | ¬ meets_sat_l(w,S,R,f)⟫
    exact ⟨X,(pt X).mpr (fun f hf => ((test f).mp hf).1),(rel R X).mpr test⟩)
  obtainₛ A,ran := ⟪ranₛ(F)⟫
  refine ⟨A,small_range Z card.1.1 count fn.1 fn.2.1 ran,?_,?_⟩
  · intro X hx
    obtain_dep ⟨R,rx⟩ := (ran X).mp hx
    exact ⟨(pt X).mp (fn.output_mem_of_pairMember rx),R,
      ((mem R).mp (fn.input_mem_of_pairMember rx)).2,
      fun f hf => ((((rel R X).mp (law R X rx)) f).mp hf).2⟩
  intro Y hy
  obtain_dep ⟨R,sub,dense,miss⟩ := restrict_code Z prod hy.2
  obtain_dep ⟨X,rx⟩ := (fn.2.1 R).mp ((mem R).mpr ⟨(power R).mpr sub,dense⟩)
  exact ⟨X,(ran X).mpr ⟨R,rx⟩,fun f hf => (((rel R X).mp (law R X rx)) f).mpr ⟨hy.1 f hf,miss f hf⟩⟩

theoremₛ small_bounded (hw : M.IsOmega w)
    (size : M.CardinalLessOrEqual pairs A w) : ¬ Unbounded_d M w S N A := by
  intro bad
  obtainₛ U,un := ⟪⋃A⟫
  exact (union_test bad.1 un).mp bad
    (countable_union Z hw size (fun X hx => (bad.1 X hx).2) (fun x hx => (un x).mp hx))

theoremₛ add_large (hw : M.IsOmega w)
    (ha : Add_d pairs w S N a) : M.mem w a := by
  obtain_dep ⟨A,⟨i,hi⟩,bad⟩ := ha.2.1
  have no (sub : M.MemberSubset a w) : False := by
    obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs sub
    exact small_bounded Z hw (ZF.exists_compositionInjection zf pairs hi hj) bad
  rcases KP.ordinal_trichotomy_l kp ha.1.1 (hw.isOrdinal kp) with eq | lt | gt
  · subst a
    exact (no (fun _ h => h)).elim
  · exact (no ((hw.isOrdinal kp).transitive.memberSubset lt)).elim
  exact gt

theoremₛ add_one (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (one : M.IsHartogsNumber pairs k w) (bn : Values.UnbLeast_d pairs w k) :
    Add_d pairs w S N k := by
  have b : (WidthCoding.functions pairs w (LeStar M w)).dual.Minimum pairs k := minimum_iff.mpr bn
  refine ⟨bn.1,(box_reduction Z hw space).dual.upper Z one.1 b.2.1,?_⟩
  rintro i hi A ⟨j,hj⟩
  obtain_dep ⟨l,hl⟩ := (one.2 i (one.1.mem hi)).mp hi
  exact small_bounded Z hw (ZF.exists_compositionInjection zf pairs hj hl)

theoremₛ cof_continuum (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (py : M.IsPowerSetOf P w) (card : M.IsCardinalOf pairs c P) (dn : Values.DomLeast_d pairs w c) :
    Cof_d pairs w S N c := by
  have d : (WidthCoding.functions pairs w (LeStar M w)).Minimum pairs c := minimum_iff.mpr dn
  apply (minimum_iff (S := inclusion M w S N)).mp
  exact ⟨card.1,base_size Z hw space py card,
    fun i hi => (box_reduction Z hw space).below Z (card.1.1.mem hi) (d.2.2 i hi)⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
