import MatrixReadings
import StemAgreement

/-! From coordinate genericity to simultaneous agreement with every real in a lower row. -/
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
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
variable {M' : Structure.{u}} (z' : M'.Models ZFC)
    (j' : M.Domain → M'.Domain) (inj' : Function.Injective j')
    (full' : ∀ a y, M'.mem y (j' a) ↔ ∃ x, M.mem x a ∧ j' x = y)
include Z z' inj' full'
local_alias "op'" => kpair_interpretation_l M' (And.left z')
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

/-- Agreement with a real from the smaller model. The outer
reading is fixed, while the dense set witnessing a match is
formed in the smaller model with the actual parameter f. -/
theoremₛ matches_from (h : Free_d M w P Q A) {H i g : M'.Domain}
    (sub : ∀ y, Entry_d M' i y H → M'.mem y (j' P))
    (gen : Generic_d M P Q P (fun p => Entry_d M' i (j' p) H))
    (read : Tune_d (op') (j' w) (j' A) H i g)
    (target : M'.IsSetFunctionFromTo (op') (j' f) (j' w) (j' w)) :
    Stem.Matches_d M' (j' w) g (j' f) := by
  have mem {x y} : M'.mem (j' x) (j' y) ↔ M.mem x y := image_member_l j' inj' full'
  have edge := image_entry_iff_l j' inj' full' (KP.exists_pair kp) z'.1
  have total n (hn : M.mem n w) : ∃ m, M.mem m w ∧ ent n m f := by
    obtain_dep ⟨y,hy,ny⟩ := target.2.2 (j' n) (mem.mpr hn)
    obtain ⟨m,hm,rfl⟩ := (full' w y).mp hy
    exact ⟨m,hm,(edge n m f).mpr ny⟩
  intro a ha
  obtain ⟨k,hk,rfl⟩ := (full' w a).mp ha
  obtain_dep ⟨n,m,p,hn,kn,hm,nm,gp,word⟩ := match_digit Z h gen total hk
  have set : ReadDigit_d M' (j' A) H i (j' n) (j' m) :=
    ⟨j' p,gp,(image_letter Z z' j' inj' full').mpr word⟩
  obtain_dep ⟨y,hy,ny⟩ := read.1.2.2 (j' n) (mem.mpr hn)
  obtain ⟨l,hl,rfl⟩ := (full' w y).mp hy
  obtain_dep ⟨u,gu,digit⟩ := (read.2 _ _ ny).2 ⟨j' m,mem.mpr hm,set⟩
  obtain ⟨q,hq,rfl⟩ := (full' P u).mp (sub _ gu)
  have eq := letter_unique h gen hn hm hl gp gu word ((image_letter Z z' j' inj' full').mp digit)
  subst l
  exact ⟨j' n,mem.mpr hn,mem.mpr kn,j' m,mem.mpr hm,ny,(edge _ _ _).mp nm⟩

/-- All elements of a set in the smaller model are covered by
the same calculation. The function-space test lives in the outer
model and is reflected only on the indicated old graphs. -/
theoremₛ matches_family (h : Free_d M w P Q A) {H i g : M'.Domain}
    (sub : ∀ y, Entry_d M' i y H → M'.mem y (j' P))
    (gen : Generic_d M P Q P (fun p => Entry_d M' i (j' p) H))
    (read : Tune_d (op') (j' w) (j' A) H i g)
    (fs : ∀ f, M'.mem f (j' X) → M'.IsSetFunctionFromTo (op') f (j' w) (j' w)) :
    ∀ f, M'.mem f (j' X) → Stem.Matches_d M' (j' w) g f := by
  intro f hf
  obtain ⟨a,ha,rfl⟩ := (full' X f).mp hf
  exact matches_from Z z' j' inj' full' h sub gen read (fs _ hf)

end Matrix
end InfinitaryCombinatorics.CountableSupport
