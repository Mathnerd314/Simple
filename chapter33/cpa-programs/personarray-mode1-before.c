// before free insertion (mode 1)
// order: GlobalCodeMotion RPO blocks, ListScheduler within-block
// pseudo-C listing of the Sea-of-Nodes graph; labels L<nid> are
// block-head node ids (cross-reference the DOT graph / frontier edges).
// Phi joins are comments; memory phis/joins and (!=0) refinement
// casts are omitted (type facts, not computations).
// NewNode sites: 4, FreeNodes: 0

// function class:Main.<clinit>  (Fun#9)
class_Main__clinit_(arg) {
  L9:  // entry
    Main._init = 1;
    t443 = run_noInline(Main, arg);  // call#438
  L441:  // after call#438
    return t443;
}

// function Main.Person.<new>  (Fun#61)
Main_Person__new_(arg0) {
  L61:  // entry
    Person *person69 = new Person;  // new#69
    person69->id = arg0;
    return person69;
}

// function run_noInline  (Fun#96)
run_noInline(seedArg) {
  L96:  // entry
    _Main_Person_Ary *_main_person_ary111 = new _Main_Person_Ary[/*bytes*/ 72];  // new#111
    _main_person_ary111->length = 8;
  L134:  // Loop#134 head, backedge from L140
    // i = phi(0, (((i + 1) << 32) >> 32));  // Phi#136
    // nextId = phi(1, (nextId + 1));  // Phi#154
    if (i < 8) goto L140; else goto L141;
  L141:  // False arm of If#139
  L180:  // Loop#180 head, backedge from L286
    // state_493 = phi(seedArg, ((state_493 * state_494) + state));  // Phi#493
    // step = phi(0, (((step + 1) << 32) >> 32));  // Phi#182
    // state = phi(3037000493, 1442695040888963407);  // Phi#482
    // nextId_234 = phi(nextId, nextId_274);  // Phi#234
    // state_494 = phi(2862933555777941757, 6364136223846793005);  // Phi#494
    // sum = phi(0, sum_325);  // Phi#324
    if (step < 64) goto L186; else goto L187;
  L187:  // False arm of If#185
  L356:  // Loop#356 head, backedge from L416
    // sum_401 = phi(sum, sum_417);  // Phi#401
    // i_358 = phi(0, (((i_358 + 1) << 32) >> 32));  // Phi#358
    if (i_358 < 8) goto L362; else goto L363;
  L363:  // False arm of If#361
    return sum_401;
  L362:  // True arm of If#361
    t377 = _main_person_ary111[byteoff ((i_358 << 3) + 8)];  // ld#377
    if (t377) goto L389; else goto L394;
  L394:  // False arm of If#388
    goto L416;
  L389:  // True arm of If#388
    t405 = t377->id;  // ld#405
  L416:  // Region#416 join
    // sum_417 = phi((sum_401 + t405), sum_401);  // Phi#417
    goto L356;
  L186:  // True arm of If#185
    if (((((((state_493 * state_494) + state) * 6364136223846793005) + 1442695040888963407) >>> 33) >>> 6) & 1) goto L223; else goto L220;
  L223:  // True arm of If#219
    t265 = _main_person_ary111[byteoff (((((((((state_493 * state_494) + state) * 6364136223846793005) + 1442695040888963407) >>> 33) >>> 3) & 7) << 3) + 8)];  // ld#265
    _main_person_ary111[byteoff ((((((((state_493 * state_494) + state) * 6364136223846793005) + 1442695040888963407) >>> 33) & 7) << 3) + 8)] = t265;
    goto L269;
  L220:  // False arm of If#219
    Person *person516 = new Person;  // new#516
    _main_person_ary111[byteoff ((((((((state_493 * state_494) + state) * 6364136223846793005) + 1442695040888963407) >>> 33) & 7) << 3) + 8)] = person516;
    person516->id = nextId_234;
  L269:  // Region#269 join
    // nextId_274 = phi((nextId_234 + 1), nextId_234);  // Phi#274
  L279:  // Loop#279 head, backedge from L340
    // sum_325 = phi(sum, sum_341);  // Phi#325
    // i_281 = phi(0, (((i_281 + 1) << 32) >> 32));  // Phi#281
    if (i_281 < 8) goto L285; else goto L286;
  L286:  // False arm of If#284
    goto L180;
  L285:  // True arm of If#284
    t300 = _main_person_ary111[byteoff ((i_281 << 3) + 8)];  // ld#300
    if (t300) goto L312; else goto L317;
  L317:  // False arm of If#311
    goto L340;
  L312:  // True arm of If#311
    t329 = t300->id;  // ld#329
  L340:  // Region#340 join
    // sum_341 = phi((sum_325 + t329), sum_325);  // Phi#341
    goto L279;
  L140:  // True arm of If#139
    Person *person502 = new Person;  // new#502
    person502->id = nextId;
    _main_person_ary111[byteoff ((i << 3) + 8)] = person502;
    goto L134;
}

