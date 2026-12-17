import BlockPreservation

/-! Collecting the portions of a name seen in the cofinal rows. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

section
variable (M : Structure.{u})

/-- A positive decision about x in the table H made by a generic
condition already in row B. -/
set_predicate Seen_d / seen_m (H G B x) in M :=
  ⟪∃ p ∈ G, p ∈ B ∧ entry_sat_l(x,p,H)⟫

set_predicate Part_d / part_m (X H G B S) in M :=
  ⟪∀ x, x ∈ S ↔ x ∈ X ∧ Seen_d(H,G,B,x)⟫

end

include Z in
theoremₛ part (X H G B : M.Domain) : ∃ S, Part_d M X H G B S := by
  obtainₛ S,mem := ⟪x ∈ X | seen_sat_l(H,G,B,x)⟫
  exact ⟨S,mem⟩

/-- The family of traces is collected in the final model, so the
countable union theorem there applies even at a singular limit. -/
theoremₛ parts (hw : M.IsOmega w) (count : M.CardinalLessOrEqual pairs A w)
    (sub : M.MemberSubset Y X)
    (small : ∀ B, M.mem B A → ∀ S, Part_d M X H G B S → M.CardinalLessOrEqual pairs S w)
    (hit : ∀ x, M.mem x Y → ∃ B, M.mem B A ∧ Seen_d M H G B x) :
    M.CardinalLessOrEqual pairs Y w := by
  obtainₛ P,py := ⟪𝒫(X)⟫
  obtainₛ F,fn,law := ⟪B ∈ A ↦ S ∈ P | part_sat_l(X,H,G,B,S)⟫ using pairs
  case total => exact fun B _ => part Z X H G B
  case unique =>
    intro B _ S L one two
    exact Z.1.eq_of_same_members S L (fun x => (one x).trans (two x).symm)
  case bound =>
    intro B S _ test
    exact (py S).mpr (fun x hx => ((test x).mp hx).1)
  refine countable_cover Z hw count fn (fun B S bs =>
    small B ((law B S).mp bs).1 S ((law B S).mp bs).2) ?_
  intro x hx
  obtain_dep ⟨B,hb,test⟩ := hit x hx
  obtain_dep ⟨S,_,bs⟩ := fn.2.2 B hb
  exact ⟨B,S,bs,(((law B S).mp bs).2 x).mpr ⟨sub x hx,test⟩⟩

include Z in
theoremₛ seen_iff {P : Structure.{u}} (z : P.Models ZFC)
    (e : M.Domain → P.Domain) (inj : Function.Injective e)
    (all : ∀ a y, P.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {U : M.Domain → Prop} {T : P.Domain}
    (filter : ∀ y, P.mem y T ↔ ∃ p, U p ∧ e p = y) :
    Seen_d P (e H) T (e B) (e x) ↔ ∃ p, U p ∧ M.mem p B ∧ Entry_d M x p H := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  constructor
  · rintro ⟨q,hq,qb,entry⟩
    obtain ⟨p,hp,rfl⟩ := (filter q).mp hq
    exact ⟨p,hp,(image_member_l e inj all).mp qb,(edge _ _ _).mpr entry⟩
  rintro ⟨p,hp,pb,entry⟩
  exact ⟨e p,(filter _).mpr ⟨p,hp,rfl⟩,(image_member_l e inj all).mpr pb,(edge _ _ _).mp entry⟩

/-- Reflect the common endpoints, one at a time. They belong to
checked ω even if the whole sequence of endpoints is new. -/
theoremₛ reflect_test {P : Structure.{u}} (e : M.Domain → P.Domain) (inj : Function.Injective e)
    (all : ∀ a y, P.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    {Y : P.Domain} (bad : Defect_d P (e w) (e c) Y)
    (sub : ∀ x, M.mem x S → P.mem (e x) Y) : Defect_d M w c S := by
  intro i hi
  obtain_dep ⟨y,hy,test⟩ := bad _ ((image_member_l e inj all).mpr hi)
  obtain ⟨j,hj,rfl⟩ := (all w y).mp hy
  exact ⟨j,hj,fun x hx => (hits_iff e inj all).mp (test _ (sub x hx))⟩

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
