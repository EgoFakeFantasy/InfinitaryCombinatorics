import MathiasAdvance

/-! Mathias fusion with one internal test per round. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

/-- Every point of the fusion is either already reserved at stage i
or belongs to that stage's tail. -/
def Fusion (I : kpair_convention_l.Interpretation M) (ω s a R c : M.Domain) : Prop :=
  M.MemberSubset c a ∧ Full_d M ω c ∧ ∀ i, M.mem i ω →
    ∃ d b, Parts_d I ω s a R i d b ∧ ∀ x, M.mem x c → M.mem x d ∨ M.mem x b

/-- Assemble the internal sequence by indexed choice and separate
the union of the reservations from the original reservoir. -/
theoremₛ fusion {B₀ : M.Domain → M.Domain → M.Domain → Prop}
    (hw : M.IsOmega ω) (rule : Rule pairs ω R B₀) (pool : StemPool_d pairs ω s a)
    (init : ∀ i, M.mem i ω → (∀ x, ¬ M.mem x i) →
      ∀ b, M.MemberSubset b a → Full_d M ω b → B₀ i s b) :
    ∃ c, Fusion pairs ω s a R c := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨L,first⟩ := start Z hw rule pool ho empty (init o ho empty)
  let ρ := ((((Definable.nilEnv ω).push ω).push s).push a).push R
  let φ : BinarySchema 4 := {
    code := closedₛ stage_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i L : φ.denote ρ i L ↔ Stage_d pairs ω s a R i L :=
    readₛ stage_sat_l pairs Z.1 ((ρ.push i).push L)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ψ : UnarySchema (4+2) := {
    code := closedₛ advances_m (.bound 2) (.bound 1) .newest }
  have move i L K : ψ.denote ((ρ.push i).push L) K ↔ Advances_d M i L K :=
    readₛ advances_sat_l M Z.1 (((ρ.push i).push L).push K) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X,F,fn,_,good,step⟩ := ZFC.class_indexed_choice_l pairs Z φ ψ ρ hw empty
    ((rel o L).mpr first) (by
      intro i j U hi ij ok
      obtain_dep ⟨V,next,adv⟩ := advance Z hw rule pool hi ij ((rel i U).mp ok)
      exact ⟨V,(rel j V).mpr next,(move i U V).mpr adv⟩)
  have acts i j U V ij iu jv := (move i U V).mp (step i j U V ij iu jv)
  let η := Definable.nilEnv ω
  let χ : BinarySchema 0 := {code := closedₛ extends_m (.bound 1) .newest}
  have read U V : χ.denote η U V ↔ Extends_d M U V :=
    readₛ extends_sat_l M Z.1 ((η.push U).push V) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf χ η hw fn (by
    intro U V W _ _ _ uv vw
    exact (read U W).mpr (extends_trans Z ((read U V).mp uv) ((read V W).mp vw))) (by
    intro i j U V ij iu jv
    exact (read U V).mpr (acts i j U V ij iu jv).1)
  obtainₛ c,law := ⟪x ∈ a | ∃ j V e y, entry_sat_l(j,V,F) ∧ kpair_sat_l(V,e,y) ∧ x ∈ e⟫
  refine ⟨c,fun x hx => ((law x).mp hx).1,?_,?_⟩
  · intro i hi
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨U,_,iu⟩ := fn.2.2 i hi
    obtain_dep ⟨V,_,jv⟩ := fn.2.2 j hj
    obtain_dep ⟨e,y,ve,n,ne,above⟩ := (acts i j U V ij iu jv).2
    obtain_dep ⟨d,b,vd,h⟩ := (rel j V).mp (good j V jv)
    obtain ⟨rfl,rfl⟩ := pairs.injective ve vd
    exact ⟨n,(law n).mpr ⟨h.1 n ne,j,V,_,_,jv,ve,ne⟩,above⟩
  intro i hi
  obtain_dep ⟨U,_,iu⟩ := fn.2.2 i hi
  obtain_dep ⟨d,b,ud,h⟩ := (rel i U).mp (good i U iu)
  refine ⟨d,b,h,?_⟩
  intro x hx
  obtain_dep ⟨_,j,V,e,y,jv,ve,xe⟩ := (law x).mp hx
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi j (fn.input_mem_of_pairMember jv)
      with same | ij | ji
  · have eq := Z.1.eq_of_same_members i j same
    subst j
    have eq := fn.1.2 i U V iu jv
    subst V
    obtain ⟨rfl,rfl⟩ := pairs.injective ud ve
    exact .inl xe
  · obtain_dep ⟨_,_,_,_,u,v,_,_,cover⟩ := (read U V).mp (chain i j U V ij iu jv)
    obtain ⟨rfl,rfl⟩ := pairs.injective ud u
    obtain ⟨rfl,rfl⟩ := pairs.injective ve v
    exact cover x xe
  obtain_dep ⟨_,_,_,_,v,u,ed,_⟩ := (read V U).mp (chain j i V U ji jv iu)
  obtain ⟨rfl,rfl⟩ := pairs.injective ud u
  obtain ⟨rfl,rfl⟩ := pairs.injective ve v
  exact .inl (ed x xe)

end Mathias

end InfinitaryCombinatorics.CountableSupport
