import Target

open Finset

variable {n : ℕ}

-- Expand without permuting factors, since the local matrices need not commute.
theorem LW.ordered {A S : Type} [Fintype A] [Semiring S]
    (F : Fin n → A → S) :
    (List.ofFn fun i => ∑ a, F i a).prod =
      ∑ x : Fin n → A, (List.ofFn fun i => F i (x i)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => F i.succ), sum_mul,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => A)), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    simp [List.ofFn_succ, Fin.consEquiv]

abbrev LW.M := Matrix (Fin 3) (Fin 3) ℕ

def LW.step (a : Fin 3) : LW.M :=
  if a = 0 then lewisWonQ43BlackStep
  else if a = 1 then lewisWonQ43WhiteStep else lewisWonQ43RookStep

def LW.parallel (B : Fin n → LW.M) :
    Matrix (LewisWonQ43ColumnStates n) (LewisWonQ43ColumnStates n) ℕ :=
  fun s t => ∏ j, B j (s j) (t j)

theorem LW.parallel_mul (B C : Fin n → LW.M) :
    LW.parallel B * LW.parallel C = LW.parallel fun j => B j * C j := by
  ext s t
  simp only [LW.parallel, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun j k => B j (s j) k * C j k (t j))]
  simp only [prod_mul_distrib]

theorem LW.parallel_one :
    LW.parallel (fun _ : Fin n => 1) = 1 := by
  ext s t
  simp only [LW.parallel, Matrix.one_apply]
  by_cases h : s = t
  · subst t
    simp
  · rw [ite_eq_right h]
    have d : ∃ j, s j ≠ t j := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨j, hj⟩ := d
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem LW.parallel_prod {k : ℕ} (B : Fin k → Fin n → LW.M) :
    (List.ofFn fun i => LW.parallel (B i)).prod =
      LW.parallel fun j => (List.ofFn fun i => B i j).prod := by
  induction k with
  | zero => simp [LW.parallel_one]
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, ih (fun i => B i.succ), LW.parallel_mul]

theorem LW.scalars {D : Type} [Fintype D] [DecidableEq D]
    (u : Fin n → ℕ) (B : Fin n → Matrix D D ℕ) :
    (List.ofFn fun i => u i • B i).prod = (∏ i, u i) • (List.ofFn B).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => u i.succ) (fun i => B i.succ),
      List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, smul_mul_assoc,
      mul_smul_comm, mul_smul]

def LW.line (x : Fin n → Fin 3) : LW.M := (List.ofFn fun i => LW.step (x i)).prod

def LW.ok (x : Fin n → Fin 3) : ℕ := LW.line x 0 0 + LW.line x 0 2

theorem LW.cell (v w : Fin 3) : lewisWonQ43CellTransfer v w =
    ∑ a : Fin 3, (LW.step a v w) • LW.step a := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp [Fin.sum_univ_succ, LW.step, lewisWonQ43CellTransfer, add_assoc, mul_comm]

theorem LW.row_expansion (n : ℕ) :
    lewisWonQ43RowTransfer n =
      ∑ x : Fin n → Fin 3, LW.ok x • LW.parallel (fun j => LW.step (x j)) := by
  ext s t
  simp only [lewisWonQ43RowTransfer, LW.cell, LW.ordered,
    Matrix.sum_apply, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [LW.scalars (fun j => LW.step (x j) (s j) (t j)) (fun j => LW.step (x j))]
  simp only [Matrix.smul_apply, smul_eq_mul, LW.ok, LW.line, LW.parallel,
    add_mul, mul_comm]

theorem LW.power (n : ℕ) : lewisWonQ43RowTransfer n ^ n =
    ∑ x : Fin n → Fin n → Fin 3,
      (∏ i, LW.ok (x i)) • LW.parallel (fun j => LW.line fun i => x i j) := by
  have h : lewisWonQ43RowTransfer n ^ n =
      (List.ofFn fun _ : Fin n => lewisWonQ43RowTransfer n).prod := by
    simp [List.ofFn_const]
  rw [h, LW.row_expansion, LW.ordered]
  refine sum_congr rfl fun x _ => ?_
  rw [LW.scalars (fun i => LW.ok (x i)) (fun i => LW.parallel fun j => LW.step (x i j)),
    LW.parallel_prod (fun i j => LW.step (x i j))]
  rfl

theorem LW.finish (B : Fin n → LW.M) :
    (∑ t : LewisWonQ43ColumnStates n,
      if ∀ j, t j ≠ 1 then LW.parallel B (fun _ => 0) t else 0) =
      ∏ j, (B j 0 0 + B j 0 2) := by
  have h (j : Fin n) : B j 0 0 + B j 0 2 =
      ∑ a : Fin 3, if a ≠ 1 then B j 0 a else 0 := by
    simp [Fin.sum_univ_succ]
  simp_rw [h]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro t _
  split
  next ht => exact prod_congr rfl fun j _ => (ite_eq_left (ht j)).symm
  next ht =>
    push Not at ht
    obtain ⟨j, hj⟩ := ht
    exact (prod_eq_zero (mem_univ j) (by simp [hj])).symm

theorem LW.expand (n : ℕ) : lewisWonQ43TransferTotal n =
    ∑ x : Fin n → Fin n → Fin 3,
      (∏ i, LW.ok (x i)) * ∏ j, LW.ok (fun i => x i j) := by
  classical
  simp only [lewisWonQ43TransferTotal, LW.power, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change _ = _ * ∏ j, (LW.line (fun i => x i j) 0 0 + LW.line (fun i => x i j) 0 2)
  rw [← LW.finish (fun j => LW.line fun i => x i j), ← sum_filter, mul_sum]

variable (x : Fin n → Fin 3)

def LW.active (k : ℕ) : Prop := ∃ i : Fin n, i.val + 1 = k ∧ x i ≠ 0

def LW.occupied (k : ℕ) : Prop :=
  ∃ j : Fin n, j.val < k ∧ x j = 2 ∧ ∀ l : Fin n, j ≤ l → l.val < k → x l ≠ 0

def LW.legal (i : Fin n) : Prop :=
  (x i = 0 → LW.active x i.val → LW.occupied x i.val) ∧
  (x i = 2 → ¬ LW.occupied x i.val)

def LW.valid (k : ℕ) : Prop := ∀ i : Fin n, i.val < k → LW.legal x i

noncomputable def LW.state (k : ℕ) : Fin 3 := by
  classical
  exact if LW.occupied x k then 2 else if LW.active x k then 1 else 0

theorem LW.active_next (i : Fin n) : LW.active x (i.val + 1) ↔ x i ≠ 0 := by
  simp [LW.active, Fin.ext_iff.symm]

theorem LW.occupied_next (i : Fin n) : LW.occupied x (i.val + 1) ↔
    x i ≠ 0 ∧ (x i = 2 ∨ LW.occupied x i.val) := by
  constructor
  · rintro ⟨j, hj, hr, run⟩
    refine ⟨run i (by omega) (by omega), ?_⟩
    by_cases e : j = i
    · exact Or.inl (e ▸ hr)
    · exact Or.inr ⟨j, by omega, hr, fun l hl ht => run l hl (by omega)⟩
  · rintro ⟨hi, hr | ⟨j, hj, hr, run⟩⟩
    · refine ⟨i, by omega, hr, fun l hl ht => ?_⟩
      have e : l = i := by omega
      exact e.symm ▸ hi
    · refine ⟨j, by omega, hr, fun l hl ht => ?_⟩
      by_cases e : l = i
      · exact e.symm ▸ hi
      · exact run l hl (by omega)

open scoped Classical

theorem LW.transition (i : Fin n) (t : Fin 3) :
    LW.step (x i) (LW.state x i.val) t =
      if LW.legal x i ∧ LW.state x (i.val + 1) = t then 1 else 0 := by
  classical
  have hi : x i = 0 ∨ x i = 1 ∨ x i = 2 := by omega
  rcases hi with hi | hi | hi <;>
    by_cases ho : LW.occupied x i.val <;> by_cases ha : LW.active x i.val <;>
    simp [LW.step, LW.legal, LW.state, LW.occupied_next, LW.active_next,
      hi, ho, ha, lewisWonQ43BlackStep, lewisWonQ43WhiteStep, lewisWonQ43RookStep, eq_comm]

theorem LW.valid_next (i : Fin n) :
    LW.valid x (i.val + 1) ↔ LW.valid x i.val ∧ LW.legal x i := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h, hi⟩ j hj
    by_cases e : j = i
    · exact e.symm ▸ hi
    · exact h j (by omega)

theorem LW.read (k : ℕ) (hk : k ≤ n) (t : Fin 3) :
    LW.line (fun j : Fin k => x (j.castLE hk)) 0 t =
      if LW.valid x k ∧ LW.state x k = t then 1 else 0 := by
  induction k generalizing t with
  | zero =>
    simp [LW.line, LW.valid, LW.state, LW.active, LW.occupied, Matrix.one_apply]
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    rw [LW.line, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, Matrix.mul_apply]
    change (∑ b, LW.line (fun j : Fin k => x (j.castLE i.isLt.le)) 0 b *
      LW.step (x i) b t) = _
    simp_rw [ih i.isLt.le]
    by_cases h : LW.valid x k
    · simp only [h, true_and, ite_mul, one_mul, zero_mul, sum_ite_eq,
        mem_univ, ite_true]
      rw [LW.transition x i, LW.valid_next x i]
      simp [i, h]
    · rw [LW.valid_next x i]
      simp [i, h]

def LW.accept : Prop := LW.valid x n ∧ (LW.active x n → LW.occupied x n)

theorem LW.indicator : LW.ok x = if LW.accept x then 1 else 0 := by
  have h (t : Fin 3) : LW.line x 0 t = if LW.valid x n ∧ LW.state x n = t then 1 else 0 :=
    LW.read x n le_rfl t
  rw [LW.ok, h, h]
  by_cases hv : LW.valid x n <;> by_cases ha : LW.active x n <;>
    by_cases ho : LW.occupied x n <;> simp [LW.accept, LW.state, hv, ha, ho]

def LW.link (i j : Fin n) : Prop :=
  ∀ l : Fin n, min i j ≤ l → l ≤ max i j → x l ≠ 0

def LW.good : Prop :=
  (∀ i j, x i = 2 → x j = 2 → LW.link x i j → i = j) ∧
  (∀ i, x i ≠ 0 → ∃ j, x j = 2 ∧ LW.link x i j)

theorem LW.cover (h : LW.good x) (k : ℕ) (ha : LW.active x k)
    (gap : ∀ i : Fin n, i.val = k → x i = 0) : LW.occupied x k := by
  obtain ⟨i, rfl, hi⟩ := ha
  obtain ⟨j, hj, run⟩ := h.2 i hi
  have ht : j.val < i.val + 1 := by
    by_contra hn
    let t : Fin n := ⟨i.val + 1, by omega⟩
    exact run t (min_le_of_left_le (by change i.val ≤ i.val + 1; omega))
      (le_max_of_le_right (by change i.val + 1 ≤ j.val; omega)) (gap t rfl)
  exact ⟨j, ht, hj, fun l lo up => run l (min_le_of_right_le lo)
    (le_max_of_le_left (by omega))⟩

theorem LW.from_good (h : LW.good x) : LW.accept x := by
  refine ⟨?_, fun ha => LW.cover x h n ha (fun i e => by omega)⟩
  intro i _
  constructor
  · intro hi ha
    exact LW.cover x h i.val ha (fun l e => (Fin.ext e : l = i).symm ▸ hi)
  · rintro hi ⟨j, hj, hr, run⟩
    have e : j = i := by
      apply h.1 j i hr hi
      intro l lo up
      rw [min_eq_left (show j ≤ i by omega)] at lo
      rw [max_eq_right (show j ≤ i by omega)] at up
      by_cases el : l = i
      · rw [el, hi]
        decide
      · exact run l lo (by omega)
    omega

theorem LW.exclude (h : LW.accept x) (i j : Fin n) (hi : x i = 2)
    (hj : x j = 2) (run : LW.link x i j) (lt : i < j) : False :=
  (h.1 j j.isLt).2 hj ⟨i, lt, hi, fun l lo up =>
    run l (min_le_of_left_le lo) (le_max_of_le_right (by omega))⟩

theorem LW.to_good (h : LW.accept x) : LW.good x := by
  constructor
  · intro i j hi hj run
    rcases lt_trichotomy i j with lt | e | lt
    · exact (LW.exclude x h i j hi hj run lt).elim
    · exact e
    · exact (LW.exclude x h j i hj hi (by
        simpa only [LW.link, min_comm j i, max_comm j i] using run) lt).elim
  intro i hi
  let s := univ.filter fun l : Fin n => i ≤ l ∧ LW.link x i l
  have start : i ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _, le_rfl, fun t lo up => ?_⟩
    simp only [min_self, max_self] at lo up
    exact (le_antisymm up lo).symm ▸ hi
  let l := s.max' ⟨i, start⟩
  obtain ⟨hil, run⟩ := (mem_filter.mp (show l ∈ s from s.max'_mem _)).2
  have hl : LW.active x (l.val + 1) :=
    (LW.active_next x l).mpr (run l (min_le_right _ _) (le_max_right _ _))
  have occupied : LW.occupied x (l.val + 1) := by
    by_cases hn : l.val + 1 = n
    · rw [hn] at hl ⊢
      exact h.2 hl
    let b : Fin n := ⟨l.val + 1, by omega⟩
    refine (h.1 b b.isLt).1 ?_ hl
    by_contra hb
    have lt : l < b := by change l.val < l.val + 1; omega
    have hs : b ∈ s := by
      have hib := hil.trans lt.le
      refine mem_filter.mpr ⟨mem_univ _, hib, fun t lo up => ?_⟩
      rw [min_eq_left hib] at lo
      rw [max_eq_right hib] at up
      by_cases e : t = b
      · exact e.symm ▸ hb
      · change t.val ≤ l.val + 1 at up
        have ne : t.val ≠ l.val + 1 := fun he => e (Fin.ext he)
        exact run t (min_le_of_left_le lo) (le_max_of_le_right (by omega))
    exact (not_le_of_gt lt) (s.le_max' b hs)
  obtain ⟨j, hj, hr, segment⟩ := occupied
  refine ⟨j, hr, fun t lo up => ?_⟩
  have ht : t ≤ l := up.trans (max_le hil (by omega))
  rcases min_le_iff.mp lo with e | e
  · exact run t (min_le_of_left_le e) (le_max_of_le_right ht)
  · exact segment t e (by omega)

abbrev LW.Board (n : ℕ) := Fin n → Fin n → Fin 3

def LW.both (y : LW.Board n) : Prop :=
  (∀ i, LW.accept (y i)) ∧ (∀ j, LW.accept (fun i => y i j))

def LW.white (y : LW.Board n) : Finset (LewisWonQ43Cell n) :=
  univ.filter fun c => y c.1 c.2 ≠ 0

def LW.rooks (y : LW.Board n) : Finset (LewisWonQ43Cell n) :=
  univ.filter fun c => y c.1 c.2 = 2

variable (y : LW.Board n)

theorem LW.w (i j : Fin n) : (i,j) ∈ LW.white y ↔ y i j ≠ 0 := by simp [LW.white]

theorem LW.r (i j : Fin n) : (i,j) ∈ LW.rooks y ↔ y i j = 2 := by simp [LW.rooks]

theorem LW.hor (i j l : Fin n) :
    lewisWonQ43SameAcross (LW.white y) (i,j) (i,l) ↔ LW.link (y i) j l := by
  simp [lewisWonQ43SameAcross, LW.link, LW.w]

theorem LW.ver (i j k : Fin n) :
    lewisWonQ43SameDown (LW.white y) (i,j) (k,j) ↔ LW.link (fun t => y t j) i k := by
  simp [lewisWonQ43SameDown, LW.link, LW.w]

theorem LW.complete : LW.both y ↔ lewisWonQ43IsCompletePlacement (LW.white y) (LW.rooks y) := by
  constructor
  · rintro ⟨rows, cols⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i,j⟩ hr
      rw [LW.w, (LW.r y i j).mp hr]
      decide
    · rintro ⟨i,j⟩ hr ⟨k,l⟩ hs ne
      rw [LW.r] at hr hs
      constructor
      · intro h
        have e : i = k := h.1
        subst k
        have d := (LW.to_good _ (rows i)).1 j l hr hs ((LW.hor y i j l).mp h)
        exact ne (congrArg (Prod.mk i) d)
      · intro h
        have e : j = l := h.1
        subst l
        have d := (LW.to_good _ (cols j)).1 i k hr hs ((LW.ver y i j k).mp h)
        exact ne (congrArg (fun t => (t,j)) d)
    · rintro ⟨i,j⟩ hw
      rw [LW.w] at hw
      obtain ⟨l, hl, ha⟩ := (LW.to_good _ (rows i)).2 j hw
      obtain ⟨k, hk, hd⟩ := (LW.to_good _ (cols j)).2 i hw
      exact ⟨⟨(i,l), (LW.r y i l).mpr hl, (LW.hor y i j l).mpr ha⟩,
        ⟨(k,j), (LW.r y k j).mpr hk, (LW.ver y i j k).mpr hd⟩⟩
  · rintro ⟨_, safe, cover⟩
    constructor
    · intro i
      apply LW.from_good
      constructor
      · intro j l hj hl run
        by_contra ne
        exact (safe (i,j) ((LW.r y i j).mpr hj) (i,l) ((LW.r y i l).mpr hl)
          (fun h => ne (congrArg Prod.snd h))).1 ((LW.hor y i j l).mpr run)
      · intro j hj
        obtain ⟨⟨k,l⟩, hr, ha⟩ := (cover (i,j) ((LW.w y i j).mpr hj)).1
        have e : i = k := ha.1
        subst k
        exact ⟨l, (LW.r y i l).mp hr, (LW.hor y i j l).mp ha⟩
    · intro j
      apply LW.from_good
      constructor
      · intro i k hi hk run
        by_contra ne
        exact (safe (i,j) ((LW.r y i j).mpr hi) (k,j) ((LW.r y k j).mpr hk)
          (fun h => ne (congrArg Prod.fst h))).2 ((LW.ver y i j k).mpr run)
      · intro i hi
        obtain ⟨⟨k,l⟩, hr, hd⟩ := (cover (i,j) ((LW.w y i j).mpr hi)).2
        have e : j = l := hd.1
        subst l
        exact ⟨k, (LW.r y k j).mp hr, (LW.ver y i j k).mp hd⟩

def LW.encode (W R : Finset (LewisWonQ43Cell n)) : LW.Board n :=
  fun i j => if (i,j) ∈ R then 2 else if (i,j) ∈ W then 1 else 0

theorem LW.decode : LW.encode (LW.white y) (LW.rooks y) = y := by
  funext i j
  simp only [LW.encode, LW.w, LW.r]
  split_ifs <;> omega

theorem LW.inverse (W R : Finset (LewisWonQ43Cell n)) (h : R ⊆ W) :
    LW.white (LW.encode W R) = W ∧ LW.rooks (LW.encode W R) = R := by
  constructor
  · ext ⟨i,j⟩
    rw [LW.w, LW.encode]
    by_cases hr : (i,j) ∈ R
    · simp [hr, h hr]
    · by_cases hw : (i,j) ∈ W <;> simp [hr, hw]
  · ext ⟨i,j⟩
    rw [LW.r, LW.encode]
    split_ifs <;> simp_all

theorem LW.weight :
    (∏ i, LW.ok (y i)) * (∏ j, LW.ok (fun i => y i j)) =
      if LW.both y then 1 else 0 := by
  simp_rw [LW.indicator]
  by_cases h : LW.both y
  · simp [h, h.1, h.2]
  rw [ite_eq_right h]
  unfold LW.both at h
  rcases not_and_or.mp h with h | h
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (ite_eq_right hi)) _
  · obtain ⟨j, hj⟩ := not_forall.mp h
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (ite_eq_right hj))

theorem LW.total (n : ℕ) :
    lewisWonQ43TransferTotal n =
      ∑ W ∈ (univ : Finset (LewisWonQ43Cell n)).powerset, lewisWonQ43RookCount W := by
  let boards := (univ : Finset (LewisWonQ43Cell n)).powerset
  let placements := fun W : Finset (LewisWonQ43Cell n) =>
    W.powerset.filter (lewisWonQ43IsCompletePlacement W)
  rw [LW.expand]
  simp_rw [LW.weight]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  change _ = ∑ W ∈ boards, (placements W).card
  rw [← card_sigma]
  refine card_bij (fun y _ => ⟨LW.white y, LW.rooks y⟩) ?_ ?_ ?_
  · intro y hy
    have h := (LW.complete y).mp (mem_filter.mp hy).2
    exact mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),
      mem_filter.mpr ⟨mem_powerset.mpr h.1, h⟩⟩
  · intro y _ z _ he
    have hw : LW.white y = LW.white z := congrArg Sigma.fst he
    have hr : LW.rooks y = LW.rooks z :=
      congrArg (fun p : Σ _ : Finset (LewisWonQ43Cell n), Finset (LewisWonQ43Cell n) =>
        p.2) he
    exact (LW.decode y).symm.trans (by rw [hw, hr, LW.decode])
  · rintro ⟨W,R⟩ hp
    have h : lewisWonQ43IsCompletePlacement W R := (mem_filter.mp (mem_sigma.mp hp).2).2
    obtain ⟨hw, hr⟩ := LW.inverse W R h.1
    refine ⟨LW.encode W R, mem_filter.mpr ⟨mem_univ _, (LW.complete _).mpr ?_⟩, ?_⟩
    · rw [hw, hr]
      exact h
    · simp only [hw, hr]

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  rw [LW.total]
  rfl
