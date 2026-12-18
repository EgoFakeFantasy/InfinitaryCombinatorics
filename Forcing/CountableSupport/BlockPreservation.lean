import BlockName

/-! Preservation of the uniform interval test for arbitrary names. -/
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

def Property (N : Structure.{u}) (C : N.Models ZFC) : N.Domain → N.Domain → Prop :=
  Thin_d (pairing C)

noncomputable def formula : Formula 1 2 := thin_m (.bound 1) .newest

theoremₛ read (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η formula ↔ Property N C (η.bound 1) (η.bound 0) :=
  thin_sat_l (pairing C) C.1 η (.bound 1) .newest

theorem closed : formula.FreeClosed := thin_m_freeClosed _ _ rfl rfl

variable {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "early" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U
local_alias "atRow" => Miller.CheckedAt Z Property w X b

theoremₛ checked_iff (base : M.mem b D) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) :
    atRow D V U ↔ Thin_d (pairing ez) (e w) (e X) := by
  refine ⟨?_,fun h => ⟨ez,e,chk,h⟩⟩
  rintro ⟨_,i,ci,thin⟩
  have eq : i = e := by
    funext a
    obtain_dep ⟨s,hs,_⟩ := zf_check_l M zf base a
    exact qval_unique_l (ci a s hs) (chk a s hs)
  subst i
  exact thin

/-- For any name of the endpoint function, the countable ground set
from the linked pieces covers every exceptional subfamily, even one
chosen after interpreting the name. -/
theoremₛ preserve (hw : M.IsOmega w) (O : Cond_order_d M D V D)
    (sigma : Frechet.Sigma_d pairs w D V) (gen : Generic_d M D V D U) (gb : U b)
    (thin : Thin_d pairs w X) : atRow D V U := by
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l O zf gen gb
  refine ⟨ez,e,chk,?_⟩
  intro d hd Y sub bad
  obtain ⟨c,hc,rfl⟩ := (all w d).mp hd
  obtain_dep ⟨f,ff,test⟩ := endpoints ez bad
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := U) f
  obtain_dep ⟨H,T,meaning⟩ := Bounding.name_table Z O w b t
  obtain_dep ⟨S,⟨g,fg⟩,inside⟩ := trapped Z hw thin hc T sigma
  refine small_subset ez (X := e S) ?_ ⟨e g,image_injection_l e inj all fg⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (all X y).mp (sub y hy)
  apply (image_member_l e inj all).mpr
  apply inside x hx
  apply Classical.byContradiction
  intro none
  let η := ((((Definable.nilEnv H).push w).push H).push c).push x
  let φ : UnarySchema 4 := {
    code := closedₛ miss_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote η q ↔ Miss_d M w H c x q :=
    readₛ miss_sat_l M Z.1 (η.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,gq,hit⟩ := Mathias.meet Z gen φ η (by
    intro p hp
    apply Classical.byContradiction
    intro miss
    exact none ⟨p,hp,fun q hq qp bad => miss ⟨q,hq,qp,(rel q).mpr bad⟩⟩)
  obtain_dep ⟨i,_,j,mark,no⟩ := (rel q).mp hit
  have ij := meaning U gen gb ez e chk all inj f val ff q gq i j mark
  exact no ((hits_iff e inj all).mp (test _ _ ij _ hy))

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
