import CategoryOrder

/-! The other half of the comparison between category and eventual domination. -/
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

open InternalRelation WidthCoding

theorem non_iff (I : kpair_convention_l.Interpretation M) :
    Non_d I w S N k ↔ (membership M w S N).dual.Minimum I k := by
  have hit X : Positive_d M w S N X ↔ (membership M w S N).dual.Covers X := by
    constructor
    · rintro ⟨sub,big⟩
      refine ⟨sub,fun Y hy => ?_⟩
      apply Classical.byContradiction
      intro none
      obtain ⟨R,dense,miss⟩ := hy.2
      exact big ⟨R,dense,fun x hx =>
        miss x (Classical.byContradiction fun no => none ⟨x,hx,no⟩)⟩
    rintro ⟨sub,all⟩
    refine ⟨sub,fun small => ?_⟩
    obtain ⟨x,hx,no⟩ := all X ⟨sub,small⟩
    exact no hx
  rw [minimum_iff]
  constructor
  · rintro ⟨card,⟨X,size,big⟩,low⟩
    exact ⟨card,⟨X,size,(hit X).mp big⟩,fun i hi A small h => low i hi A small ((hit A).mpr h)⟩
  rintro ⟨card,⟨X,size,big⟩,low⟩
  exact ⟨card,⟨X,size,(hit X).mpr big⟩,fun i hi A small h => low i hi A small ((hit A).mp h)⟩

theoremₛ avoids_of_bound (hw : M.IsOmega w)
    (fg : M.IsSetFunctionFromTo pairs g w w) (bound : ∀ f, M.mem f X → LeStar M w f g) :
    EventuallyDifferent.Avoids_d pairs w X := by
  obtain_dep ⟨h,fh,up⟩ := later_point Z (Stem.infinite_omega hw)
  obtain_dep ⟨d,fd,law⟩ := ZF.exists_compositionFunction zf pairs fg fh
  refine ⟨d,fd,fun f hf => ?_⟩
  obtain_dep ⟨n,hn,le⟩ := bound f hf
  refine ⟨n,hn,fun i hi ni a y ia iy eq => ?_⟩
  obtain_dep ⟨_,x,ix,xy⟩ := (law i y).mp iy
  have lt := (up x y xy).1
  subst y
  rcases le i hi ni a x ia ix with eq | ax
  · exact KP.mem_irrefl_d kp a (eq.symm ▸ lt)
  exact KP.mem_irrefl_d kp a (((hw.isOrdinal kp).mem (fd.output_mem_of_pairMember iy)).transitive x lt a ax)

theoremₛ bounded_meager (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (fg : M.IsSetFunctionFromTo pairs g w w) (bound : ∀ f, M.mem f X → LeStar M w f g) :
    Meager_d M w S X :=
  avoided Z hw space (avoids_of_bound Z hw fg bound)

section
variable (M : Structure.{u})
private set_predicate Cone_d / cone_m (w N g X) in M :=
  ⟪∀ f, f ∈ X ↔ f ∈ N ∧ Values.eventually_sat_l(w,f,g)⟫

private set_predicate Same_d / same_m (x y) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(x,y)⟫
end

theoremₛ identity_map {Q : M.Domain → Prop} (mem : ∀ x, M.mem x X ↔ Q x) :
    ∃ a, Maps pairs Q Q a ∧ ∀ x y, Entry_d M x y a → x = y := by
  let ρ := Definable.nilEnv X
  let φ : BinarySchema 0 := { code := closedₛ same_m (.bound 1) .newest }
  have rel x y : φ.denote ρ x y ↔ Same_d M x y :=
    readₛ same_sat_l M Z.1 ((ρ.push x).push y) (.bound 1) .newest
  exact select_map Z φ ρ mem mem rel (fun x hx => ⟨x,hx,rfl⟩)

/-- The incidence relation of the meager ideal reduces to eventual
domination by assigning to g all reals eventually bounded by g. -/
theoremₛ cone_reduction (hw : M.IsOmega w) (space : Space_d pairs w S N) :
    (membership M w S N).Reduces (functions pairs w (LeStar M w)) pairs := by
  obtain_dep ⟨D,mem⟩ := ideal Z w S N
  obtain_dep ⟨a,fa,id⟩ := identity_map Z (X := N) (Q := fun x => M.mem x N) (fun _ => Iff.rfl)
  have fns : M.IsFunctionSpace pairs N w w := space.2
  let ρ := ((Definable.nilEnv w).push w).push N
  let φ : BinarySchema 2 := {
    code := closedₛ cone_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel g X : φ.denote ρ g X ↔ Cone_d M w N g X :=
    readₛ cone_sat_l M Z.1 ((ρ.push g).push X)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,law⟩ := select_map Z φ ρ fns mem rel (by
    intro g fg
    obtainₛ X,test := ⟪f ∈ N | Values.eventually_sat_l(w,f,g)⟫
    exact ⟨X,⟨fun f hf => ((test f).mp hf).1,
      bounded_meager Z hw space.1 fg (fun f hf => ((test f).mp hf).2)⟩,test⟩)
  refine ⟨a,b,⟨fa.1,?_⟩,fb,?_⟩
  · intro f hf
    obtain_dep ⟨x,hx,fx⟩ := fa.2 f hf
    exact ⟨x,(fns x).mp hx,fx⟩
  intro f x g X hf _ fx gx le
  have eq := id f x fx
  subst x
  exact ((law g X gx) f).mpr ⟨hf,le⟩

theoremₛ b_le_non (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (hb : Values.UnbLeast_d pairs w b) (hn : Non_d pairs w S N k) : b = k ∨ M.mem b k :=
  (cone_reduction Z hw space).dual.le Z (minimum_iff.mpr hb) ((non_iff _).mp hn)

theoremₛ cov_le_d (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (hc : Cov_d pairs w S N c) (hd : Values.DomLeast_d pairs w d) : c = d ∨ M.mem c d :=
  (cone_reduction Z hw space).le Z (minimum_iff.mpr hc) (minimum_iff.mpr hd)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
