import RectangleSupports

/-! Small families and generics on the remaining coordinates of the same matrix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
variable (box : Box pairs w b δ γ W X L F' G' D V P Q A T t)
include box
variable (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))

/-- One set of coordinate filters, chosen before the size bound
and the new family. Apart from ≤ μ ground indices, every coordinate
is generic over the very same intermediate extension containing
that family. Both check maps commute with its inclusion. -/
theoremₛ simultaneous :
    ∃ H : (large).Domain,
      (∀ a y, Entry_d (large) a y H → a ∈ e γ ∧ y ∈ e P) ∧
      ∀ μ N, M.IsInfiniteCardinal pairs w μ → card N μ →
      ∀ Y, (large).CardinalLessOrEqual (op) Y (e μ) →
      (∀ x, x ∈ Y → (large).MemberSubset x (e N)) →
      ∃ S F G B R I, Cell_d M L S F G ∧ ent γ B F ∧ ent γ R G ∧ card I μ ∧
        (∀ i, M.mem i I ↔ M.mem i γ ∧ Pick_d M S i A T t) ∧
        ∃ ι, PrefixMap Z B R D V Ω ι ∧ (∃ y, ι y = Y) ∧
          ∃ j : M.Domain → (small).Domain, (∀ a, ι (j a) = e a) ∧ Function.Injective j ∧
            (∀ a y, y ∈ j a ↔ ∃ z, M.mem z a ∧ j z = y) ∧
            ∀ i, M.mem i γ → ¬M.mem i I →
              Generic_d (small) (j P) (j Q) (j P) (fun y => Entry_d (large) (e i) (ι y) H) := by
  have row := Box.row Z box
  obtain_dep ⟨f,nf⟩ := coordinate_name Z row.base γ P t
  obtain_dep ⟨H,vf⟩ := name_value_l (R := V) (z := D) (U := Ω) nf.1
  refine ⟨H,?_,?_⟩
  · intro a y key
    obtain_dep ⟨i,hi,eq,p,hp,py⟩ := (coordinate_value Z row gen e chk full nf vf a y).mp key
    exact ⟨(full _ _).mpr ⟨i,hi,eq⟩,(full _ _).mpr ⟨p,hp.1,py⟩⟩
  intro μ N inf size Y bound sub
  obtain_dep ⟨S,F,G,B,R,I,lo,hb,hr,si,law,ι,inc,mem⟩ :=
    reflect_small Z box gen e chk full C₀ inf size bound sub
  have stage := ((box.matrix.2.2.1 _ _ _).mp lo).2.1.stages γ B R hb hr
  obtain_dep ⟨p,hp⟩ := inc.generic.inhabited
  have gb := inc.generic.upward p b hp stage.base (stage.top _ hp.1)
  obtain_dep ⟨j,cj,fj,ij⟩ := check_map_l stage.order zf inc.generic gb
  have align a : ι (j a) = e a := by
    obtain_dep ⟨v,cv,_⟩ := zf_check_l M zf stage.base a
    exact qval_unique_l (inc.names _ _ (cj a v cv)) (chk a v cv)
  refine ⟨S,F,G,B,R,I,lo,hb,hr,si,law,ι,inc,mem,j,align,ij,fj,?_⟩
  intro i hi out
  have miss : ¬Pick_d M S i A T t := fun h => out ((law i).mpr ⟨hi,h⟩)
  obtain_dep ⟨k,agree,_,_,generic⟩ :=
    coordinate_family Z box gen e chk full inj nf vf lo hb hr inc hi miss
  have eq : j = k := funext fun a => inc.injective ((align a).trans (agree a).symm)
  rw [eq]
  exact generic

omit box gen chk full inj C₀ in
theoremₛ fresh (big : ¬card γ μ) (small' : card I μ) : ∃ i, M.mem i γ ∧ ¬M.mem i I := by
  apply Classical.byContradiction
  intro no
  have sub : M.MemberSubset γ I := fun i hi => Classical.byContradiction fun bad => no ⟨i,hi,bad⟩
  obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨g,hg⟩ := small'
  exact big (ZF.exists_compositionInjection zf pairs hf hg)

end Matrix
end InfinitaryCombinatorics.CountableSupport
