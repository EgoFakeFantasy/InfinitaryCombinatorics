import RandomTrialImage

/-! The random-point interval property and its finite approximations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable (M : Structure.{u}) in
set_predicate At_d / at_m (F n p H l) in M :=
  ⟪∃ a, RandomTree.tag_sat_l(a,p,H,l) ∧ entry_sat_l(n,a,F)⟫

section
variable {L : Structure.{u}} (z₀ : L.Models ZFC) (e₀ : M.Domain → L.Domain)
    (inj : Function.Injective e₀) (all : ∀ a y, L.mem y (e₀ a) ↔ ∃ u, M.mem u a ∧ e₀ u = y)

include Z z₀ all in
theoremₛ at_iff (F : L.Domain) (n p H l : M.Domain) :
    At_d L F (e₀ n) (e₀ p) (e₀ H) (e₀ l) ↔ Trial M e₀ F n p H l := by
  constructor
  · rintro ⟨a,ha,na⟩
    exact trial_of_tag Z z₀ e₀ all na ha
  rintro ⟨a,ha,na⟩
  exact ⟨_,image_tag e₀ all ha,na⟩

include inj all in
theoremₛ window_iff (hw : M.IsOmega w) (nat : L.IsOmega (e₀ w)) (alpha : Alphabet_d pairs w E)
    (kw : M.MemberSubset k w) :
    Window_d (pairing z₀) (e₀ E) (e₀ J) (e₀ x) (e₀ n) (e₀ k) (e₀ l) (e₀ H) (e₀ p) ↔
      Window_d pairs E J x n k l H p := by
  have mem {a b} : L.mem (e₀ a) (e₀ b) ↔ M.mem a b := image_member_l e₀ inj all
  have edge := image_entry_iff_l e₀ inj all (KP.exists_pair kp) z₀.1
  constructor
  · intro h j hj i hi in' ij c hit lit
    exact h _ (mem.mpr hj) _ (mem.mpr hi) (fun t => in' (mem.mp t)) ((edge i j J).mp ij)
      _ (Bounding.mark_image e₀ all hit) ((lit_iff Z z₀ e₀ inj all hw nat alpha (kw i hi)).mpr lit)
  intro h y hy a ha an ay c hit lit
  obtain ⟨j,hj,rfl⟩ := (all l y).mp hy
  obtain ⟨i,hi,rfl⟩ := (all k a).mp ha
  obtain_dep ⟨r,v,rv,ri,rfl⟩ := Bounding.mark_pull Z z₀ e₀ inj all hit
  have eq := inj ri
  subst r
  exact h j hj i hi (fun t => an (mem.mpr t)) ((edge i j J).mpr ay) v rv
    ((lit_iff Z z₀ e₀ inj all hw nat alpha (kw i hi)).mp lit)
end

/-- The input sequence is internal to the lifted hull. Its entries
are checked old trials. The upper bound r is allowed to depend on
the whole prefix generic. -/
def ListAt (w B R D V Q N r : M.Domain) (Ω : M.Domain → Prop)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain) (F : (later).Domain) : Prop :=
  Ng_mem_d M B R B Ω N F ∧ (∃ W, (later).IsSetFunctionFromTo (pairing ez) F (e w) W) ∧
    ∀ n, M.mem n w → ∃ p H l, Active M B D V Ω p ∧ M.mem p N ∧ ent p r V ∧
      M.mem H Q ∧ M.mem H N ∧ M.mem l w ∧ Trial M e F n p H l

def Valid (w b B R D V Q N m τ θ : M.Domain) : Prop :=
  Name_d M B θ ∧ ∀ Ω, Generic_d M B R B Ω → Ω m →
    let L := extension_l M zf B R B Ω
    ∀ (ez : L.Models ZFC) (e : M.Domain → L.Domain),
      (∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a)) →
      ∀ r, Qval_d M B R B Ω τ (e r) → ∀ F, Qval_d M B R B Ω θ F →
        ListAt Z w B R D V Q N r Ω ez e F

/-- Success up to a cutoff k. With k = w this is the full demand.
The index is chosen in the extension, independently of the digit
and of the condition in the generic filter. -/
def Succeeds (w b D V Q E J x k s θ : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → Ω s →
    let L := extension_l M zf D V D Ω
    ∀ e : M.Domain → L.Domain, (∀ a c, Check_d M b a c → Qval_d M D V D Ω c (e a)) →
      ∀ F, Qval_d M D V D Ω θ F →
        ∃ n p H l, M.mem n w ∧ Ω p ∧ M.mem H Q ∧ M.mem l w ∧
          Trial M e F n p H l ∧ ∀ q, Ω q → Window_d pairs E J x n k l H q

/-- The interval property is only needed for strict intervals.
m is kept as the exact restriction of the output. -/
def Interval (w b α B R D V N E J x : M.Domain) : Prop :=
  ∀ m, Mstr_d M B R B N m → Master Z w b B R N E J x m →
    ∀ τ K, Row_quot_d pairs α B b D N K → Name_d M B τ → Mem_force_d M B R B m τ K →
      ∀ Q θ, Stock_d M w D V Q → M.mem Q N → Valid Z w b B R D V Q N m τ θ →
        ∃ s, Mstr_d M D V D N s ∧ M.IsRestrictionOf pairs m s α ∧
          Row_quot_lower_d pairs α B R b D V N τ m s ∧ Master Z w b D V N E J x s ∧
          Succeeds Z w b D V Q E J x w s θ

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
